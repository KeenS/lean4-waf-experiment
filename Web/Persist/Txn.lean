/-
Transactions for the rels relation layer.

`committed` is the catalog a crash keeps. `txn` is the one open
transaction. A statement updates `txn` only after its writes and its
inclusion dependencies succeed. A failure leaves `txn` as it was, so
earlier statements of that transaction stay. `script` is autocommit:
any failure restores `committed`. `transaction` commits when its body
returns ok and restores `committed` when the body returns an error.
`rollbackTxn` and `crash` drop `txn`. `durable` does not read `txn`,
so an open transaction is not visible outside it. A second `beginTxn`
is `busy`.

Durability of this machine is the commit boundary. It does not write
pages. `Web.Rel.Engine` commits the same catalog through `Format`.
-/

import Web.Persist.Algebra
import Web.Persist.Tree

namespace Web.Rel.Algebra

/-- `(child attrs) ⊆ (parent attrs)` on base relvars. -/
structure Inclusion where
  name : String
  child : String
  childAttrs : List String
  parent : String
  parentAttrs : List String
  deriving Repr

/-- One index plus the group counts last written for a distinct index. -/
structure IndexInfo where
  spec : IndexDef
  groups : List (List Value × Nat) := []

/-- Base relvars, inclusions, and the catalog objects around them. -/
structure Catalog where
  db : Db
  inclusions : List Inclusion
  views : List (String × RelExpr) := []
  types : List TypeDecl := []
  indexes : List IndexInfo := []
  preds : List (String × BoolExpr) := []
  userVersion : Int := 0
  schemaVersion : Nat := 0

def Catalog.empty : Catalog where
  db := Db.empty
  inclusions := []

/-- `committed` survives `crash`. `txn` is absent or the one open transaction. -/
structure Database where
  committed : Catalog
  txn : Option Catalog

def Database.empty : Database where
  committed := Catalog.empty
  txn := none

/-- What the open transaction reads. Outside a transaction this is `committed`. -/
def Database.current (db : Database) : Catalog :=
  db.txn.getD db.committed

/-- What a crash restores, and what a second transaction is allowed to see. -/
def Database.durable (db : Database) : Catalog :=
  db.committed

/-- Drop the open transaction. `committed` stays. -/
def crash (db : Database) : Database where
  committed := db.committed
  txn := none

inductive Act where
  | write (writes : List Write)
  | declare (name : String) (heading : Heading) (key : List String)
      (tuples : List (List Value))
  | inclusion (constraint : Inclusion)
  | declareRel (name : String) (heading : Heading) (keys : List (List String))
      (tuples : List (List Value))
  | typeDef (decl : TypeDecl)
  | view (name : String) (body : RelExpr)
  | index (spec : IndexDef)
  | constraint (name : String) (pred : BoolExpr)
  | drop (kind : DropKind) (name : String)
  | rename (src dst : String)
  | userVersion (version : Int)

/-- A step returns the database to keep with the value, or with the error. -/
inductive Status (α : Type) where
  | ok (db : Database) (value : α)
  | err (db : Database) (error : RelError)

def projectRows (ords : List Nat) : List (List Value) → Except RelError (List (List Value))
  | [] => .ok []
  | row :: rows =>
    match takeIdx row ords with
    | .error e => .error e
    | .ok key =>
      match projectRows ords rows with
      | .error e => .error e
      | .ok rest => .ok (key :: rest)

def inclusionHolds (cat : Catalog) (c : Inclusion) : Except RelError Bool := do
  let child ← match cat.db.get c.child with
    | some v => pure v
    | none => .error (.type s!"relation `{c.child}`")
  let parent ← match cat.db.get c.parent with
    | some v => pure v
    | none => .error (.type s!"relation `{c.parent}`")
  let childOrds ← indices child.body.heading c.childAttrs
  let parentOrds ← indices parent.body.heading c.parentAttrs
  let leftHeading ← headingAt child.body.heading childOrds
  let rightHeading ← headingAt parent.body.heading parentOrds
  if leftHeading.equiv rightHeading then
    let left ← projectRows childOrds child.body.tuples
    let right ← projectRows parentOrds parent.body.tuples
    let covered := cat.indexes.any fun info =>
      info.spec.rel == c.parent &&
        (info.spec.attrs.isPrefixOf c.parentAttrs || c.parentAttrs.isPrefixOf info.spec.attrs)
    if covered then
      let tree := treeOf right
      pure (left.all fun key => treeGet tree key)
    else
      pure (left.all fun key => right.any fun held => held == key)
  else
    .error (.type s!"inclusion `{c.name}` headings differ")

/-- Every stored inclusion holds, or the first failure. -/
def enforce (cat : Catalog) : List Inclusion → Except RelError Unit
  | [] => .ok ()
  | c :: cs =>
    match inclusionHolds cat c with
    | .ok true => enforce cat cs
    | .ok false => .error (.constraint s!"inclusion `{c.name}` is false")
    | .error e => .error e

def holdsPred (cat : Catalog) (pred : BoolExpr) : Except RelError Bool := do
  let pred ← inlineBool cat.views [] pred
  evalBool { Ctx.of cat.db with types := cat.types } pred

/-- Every stored database predicate holds, or the first failure. -/
def enforcePreds (cat : Catalog) : List (String × BoolExpr) → Except RelError Unit
  | [] => .ok ()
  | (name, pred) :: rest =>
    match holdsPred cat pred with
    | .ok true => enforcePreds cat rest
    | .ok false => .error (.constraint s!"constraint `{name}` is false")
    | .error e => .error e

/-- Install `next` only when its inclusions and database predicates hold. -/
def publish (next : Catalog) : Except RelError Catalog :=
  match enforce next next.inclusions with
  | .error e => .error e
  | .ok () =>
    match enforcePreds next next.preds with
    | .error e => .error e
    | .ok () => .ok next

def groupCounts (heading : Heading) (attrs : List String) (rows : List (List Value)) :
    Except RelError (List (List Value × Nat)) := do
  let ords ← keyOrds heading attrs
  let groups ← bucket ords rows
  pure (groups.map fun (k, rs) => (k, rs.length))

def refreshIndexes (cat : Catalog) : Except RelError Catalog := do
  let indexes ← cat.indexes.mapM fun info => do
    match cat.db.get info.spec.rel with
    | none => pure info
    | some v =>
      pure { info with groups := ← groupCounts v.body.heading info.spec.attrs v.body.tuples }
  pure { cat with indexes }

/-- Refresh index counts, then publish. `ddl` bumps `schemaVersion`. -/
def finish (cat : Catalog) (ddl : Bool) : Except RelError Catalog :=
  match refreshIndexes cat with
  | .error e => .error e
  | .ok cat' =>
    publish (if ddl then { cat' with schemaVersion := cat'.schemaVersion + 1 } else cat')

def targetsSys : Write → Bool
  | .assign n _ | .insert n _ | .delete n _ | .update n _ _ => n.startsWith "sys."

def typeNameOf : TypeDecl → String
  | .possrep name _ _ => name
  | .union name _ _ _ => name

def addType (cat : Catalog) (decl : TypeDecl) : Except RelError Catalog := do
  let name := typeNameOf decl
  if builtinType name || name.startsWith "sys." then
    .error (.type s!"type `{name}`")
  else if cat.types.any fun d => typeNameOf d == name then
    .error (.type s!"type `{name}`")
  else
    match decl with
    | .union _ params _ (some _) =>
      if !params.isEmpty then .error (.type "a template cannot carry a constraint")
      else pure { cat with types := decl :: cat.types }
    | _ => pure { cat with types := decl :: cat.types }

def addView (cat : Catalog) (name : String) (body : RelExpr) : Except RelError Catalog := do
  if name.startsWith "sys." then .error (.type s!"`{name}` is reserved")
  else if (cat.db.get name).isSome || cat.views.any fun p => p.1 == name then
    .error (.type s!"view `{name}`")
  else
    let _ ← inlineRel cat.views [name] body
    pure { cat with views := (name, body) :: cat.views }

def addIndex (cat : Catalog) (spec : IndexDef) : Except RelError Catalog := do
  if spec.name.startsWith "sys." then .error (.type s!"`{spec.name}` is reserved")
  else if cat.indexes.any fun i => i.spec.name == spec.name then
    .error (.type s!"index `{spec.name}`")
  else
    match cat.db.get spec.rel with
    | none => .error (.type s!"relation `{spec.rel}`")
    | some v => do
      let _ ← keyOrds v.body.heading spec.attrs
      pure { cat with indexes := { spec := spec } :: cat.indexes }

def asInclusion (name : String) (pred : BoolExpr) : Option Inclusion :=
  match pred with
  | .relCmp (.project (.var child) (.only childAttrs)) .subsetEq
      (.project (.var parent) (.only parentAttrs)) =>
    some { name, child, childAttrs, parent, parentAttrs }
  | _ => none

def addConstraint (cat : Catalog) (name : String) (pred : BoolExpr) : Except RelError Catalog := do
  if cat.preds.any fun p => p.1 == name || cat.inclusions.any fun c => c.name == name then
    .error (.type s!"constraint `{name}`")
  else
    match asInclusion name pred with
    | some c => pure { cat with inclusions := c :: cat.inclusions }
    | none => pure { cat with preds := (name, pred) :: cat.preds }

def dropRel (cat : Catalog) (name : String) : Except RelError Catalog := do
  if name.startsWith "sys." then .error (.type s!"`{name}` is not a base relation")
  else if cat.views.any fun p => p.1 == name then .error (.type s!"`{name}` is a view")
  else
    match cat.db.get name with
    | none => .error (.type s!"relation `{name}`")
    | some _ =>
      if cat.views.any fun p => mentionsRel name p.2 then
        .error (.type s!"a view still mentions `{name}`")
      else
        let db := { cat.db with vars := cat.db.vars.filter fun p => !(p.1 == name) }
        let indexes := cat.indexes.filter fun i => !(i.spec.rel == name)
        pure { cat with db, indexes }

def dropView (cat : Catalog) (name : String) : Except RelError Catalog := do
  if name.startsWith "sys." then .error (.type s!"`{name}` is reserved")
  else if !(cat.views.any fun p => p.1 == name) then
    .error (.type s!"view `{name}`")
  else if cat.views.any fun p => !(p.1 == name) && mentionsRel name p.2 then
    .error (.type s!"a view still mentions `{name}`")
  else
    pure { cat with views := cat.views.filter fun p => !(p.1 == name) }

def dropIndex (cat : Catalog) (name : String) : Except RelError Catalog := do
  if !(cat.indexes.any fun i => i.spec.name == name) then
    .error (.type s!"index `{name}`")
  else
    pure { cat with indexes := cat.indexes.filter fun i => !(i.spec.name == name) }

def dropConstraint (cat : Catalog) (name : String) : Except RelError Catalog := do
  let inPred := cat.preds.any fun p => p.1 == name
  let inInc := cat.inclusions.any fun c => c.name == name
  if !(inPred || inInc) then .error (.type s!"constraint `{name}`")
  else
    pure { cat with
      preds := cat.preds.filter fun p => !(p.1 == name)
      inclusions := cat.inclusions.filter fun c => !(c.name == name) }

def dropType (cat : Catalog) (name : String) : Except RelError Catalog := do
  if builtinType name then .error (.type s!"type `{name}`")
  else if !(cat.types.any fun d => typeNameOf d == name) then
    .error (.type s!"type `{name}`")
  else
    pure { cat with types := cat.types.filter fun d => !(typeNameOf d == name) }

def dropAct (cat : Catalog) : DropKind → String → Except RelError Catalog
  | .relation, name => dropRel cat name
  | .view, name => dropView cat name
  | .index, name => dropIndex cat name
  | .constraint, name => dropConstraint cat name
  | .type, name => dropType cat name

def renameRel (cat : Catalog) (src dst : String) : Except RelError Catalog := do
  if src.startsWith "sys." || dst.startsWith "sys." then
    .error (.type "reserved name")
  else if cat.views.any fun p => p.1 == src then
    .error (.type "rename of a view")
  else if (cat.db.get dst).isSome || cat.views.any fun p => p.1 == dst then
    .error (.type s!"relation `{dst}`")
  else
    match cat.db.get src with
    | none => .error (.type s!"relation `{src}`")
    | some v =>
      let vars := (dst, v) :: cat.db.vars.filter fun p => !(p.1 == src)
      let indexes := cat.indexes.map fun i =>
        if i.spec.rel == src then { i with spec := { i.spec with rel := dst } } else i
      pure { cat with db := { vars := vars }, indexes }

def addDeclare (cat : Catalog) (name : String) (heading : Heading) (key : List String)
    (tuples : List (List Value)) : Except RelError Catalog := do
  if name.startsWith "sys." then .error (.type s!"`{name}` is not a base relation")
  else if cat.views.any fun p => p.1 == name then .error (.type s!"relation `{name}`")
  else
    match cat.db.get name with
    | some _ => .error (.type s!"relation `{name}`")
    | none => do
      let db ← declare cat.db name heading key tuples
      pure { cat with db }

def addDeclareRel (cat : Catalog) (name : String) (heading : Heading)
    (keys : List (List String)) (tuples : List (List Value)) : Except RelError Catalog := do
  if name.startsWith "sys." then .error (.type s!"`{name}` is not a base relation")
  else if cat.views.any fun p => p.1 == name then .error (.type s!"relation `{name}`")
  else
    match cat.db.get name with
    | some _ => .error (.type s!"relation `{name}`")
    | none => do
      let db ← declareRel cat.db name heading keys tuples
      pure { cat with db }

def perform (cat : Catalog) : Act → Except RelError Catalog
  | .write writes =>
    if writes.any targetsSys then
      .error (.type "is not a base relation")
    else
      match inlineWrites cat.views writes with
      | .error e => .error e
      | .ok writes' =>
        match execIn cat.db cat.types writes' with
        | .error e => .error e
        | .ok (db, _) => finish { cat with db := db } false
  | .declare name heading key tuples =>
    match addDeclare cat name heading key tuples with
    | .error e => .error e
    | .ok cat' => finish cat' true
  | .inclusion c =>
    if cat.inclusions.any fun old => old.name == c.name then
      .error (.type s!"constraint `{c.name}`")
    else
      finish { cat with inclusions := c :: cat.inclusions } true
  | .declareRel name heading keys tuples =>
    match addDeclareRel cat name heading keys tuples with
    | .error e => .error e
    | .ok cat' => finish cat' true
  | .typeDef decl =>
    match addType cat decl with
    | .error e => .error e
    | .ok cat' => finish cat' true
  | .view name body =>
    match addView cat name body with
    | .error e => .error e
    | .ok cat' => finish cat' true
  | .index spec =>
    match addIndex cat spec with
    | .error e => .error e
    | .ok cat' => finish cat' true
  | .constraint name pred =>
    match addConstraint cat name pred with
    | .error e => .error e
    | .ok cat' => finish cat' true
  | .drop kind name =>
    match dropAct cat kind name with
    | .error e => .error e
    | .ok cat' => finish cat' true
  | .rename src dst =>
    match renameRel cat src dst with
    | .error e => .error e
    | .ok cat' => finish cat' true
  | .userVersion version =>
    if decide (version < 0) then .error (.type "USER_VERSION")
    else finish { cat with userVersion := version } false

/-- One statement inside the open transaction. Failure keeps `db`. -/
def step (db : Database) (act : Act) : Status Unit :=
  match db.txn with
  | none => .err db (.type "no transaction is open")
  | some cat =>
    match perform cat act with
    | .ok cat' => .ok { db with txn := some cat' } ()
    | .error e => .err db e

/-- Statements inside one transaction. A failure keeps the successful prefix. -/
def steps (db : Database) : List Act → Status Unit
  | [] => .ok db ()
  | act :: acts =>
    match step db act with
    | .err db' e => .err db' e
    | .ok db' _ => steps db' acts

def beginTxn (db : Database) : Status Unit :=
  match db.txn with
  | some _ => .err db .busy
  | none => .ok { db with txn := some db.committed } ()

def commitTxn (db : Database) : Status Unit :=
  match db.txn with
  | none => .err db (.type "no transaction is open")
  | some cat => .ok { committed := cat, txn := none } ()

def rollbackTxn (db : Database) : Status Unit :=
  match db.txn with
  | none => .err db (.type "no transaction is open")
  | some _ => .ok { committed := db.committed, txn := none } ()

/-- Autocommit. One failure restores the catalog from before the script. -/
def script (db : Database) (acts : List Act) : Status Unit :=
  match db.txn with
  | some _ => .err db .busy
  | none =>
    match steps { db with txn := some db.committed } acts with
    | .ok db' _ => commitTxn db'
    | .err _ e => .err db e

/-- Commit when `body` returns ok. An error restores `db`. -/
def transaction (db : Database) (body : Database → Status Unit) : Status Unit :=
  match db.txn with
  | some _ => .err db .busy
  | none =>
    let opened := { db with txn := some db.committed }
    match body opened with
    | .ok db' _ => commitTxn db'
    | .err _ e => .err db e

theorem crash_recovers (db : Database) :
    (crash db).txn = none ∧ (crash db).committed = db.committed := by
  constructor
  · rfl
  · rfl

theorem durable_committed (db : Database) : db.durable = db.committed := rfl

theorem enforce_mem (cat : Catalog) (cs : List Inclusion) (c : Inclusion)
    (hm : c ∈ cs) (h : enforce cat cs = .ok ()) :
    inclusionHolds cat c = .ok true := by
  induction cs generalizing c with
  | nil => cases hm
  | cons head tail ih =>
    unfold enforce at h
    cases hm with
    | head =>
      cases hin : inclusionHolds cat head with
      | ok bit =>
        cases bit with
        | true =>
          simp [hin] at h
          rfl
        | false => simp [hin] at h
      | error err => simp [hin] at h
    | tail _ hmem =>
      cases hin : inclusionHolds cat head with
      | ok bit =>
        cases bit with
        | true =>
          simp [hin] at h
          exact ih c hmem h
        | false => simp [hin] at h
      | error err => simp [hin] at h

theorem publish_enforced (next got : Catalog) (h : publish next = .ok got) :
    got = next ∧ enforce got got.inclusions = .ok () := by
  unfold publish at h
  cases hen : enforce next next.inclusions with
  | ok u =>
    cases u
    simp [hen] at h
    cases hpred : enforcePreds next next.preds with
    | ok v =>
      cases v
      simp [hpred] at h
      cases h
      exact ⟨rfl, hen⟩
    | error err => simp [hpred] at h
  | error err => simp [hen] at h

theorem finish_enforced (cat : Catalog) (ddl : Bool) (got : Catalog)
    (h : finish cat ddl = .ok got) : enforce got got.inclusions = .ok () := by
  unfold finish at h
  cases href : refreshIndexes cat with
  | error err => simp [href] at h
  | ok cat' =>
    simp [href] at h
    exact (publish_enforced _ _ h).2

theorem perform_enforced (cat got : Catalog) (act : Act)
    (h : perform cat act = .ok got) :
    enforce got got.inclusions = .ok () := by
  cases act with
  | write writes =>
    unfold perform at h
    cases hsys : writes.any targetsSys with
    | true => simp [hsys] at h
    | false =>
      simp [hsys] at h
      cases hinline : inlineWrites cat.views writes with
      | error err => simp [hinline] at h
      | ok writes' =>
        simp [hinline] at h
        cases hex : execIn cat.db cat.types writes' with
        | error err => simp [hex] at h
        | ok produced =>
          cases produced with
          | mk db' _ =>
            simp [hex] at h
            exact finish_enforced _ _ _ h
  | declare name heading key tuples =>
    unfold perform at h
    cases hdec : addDeclare cat name heading key tuples with
    | error err => simp [hdec] at h
    | ok cat' =>
      simp [hdec] at h
      exact finish_enforced _ _ _ h
  | inclusion c =>
    unfold perform at h
    cases hdup : cat.inclusions.any fun old => old.name == c.name with
    | true => simp [hdup] at h
    | false =>
      simp [hdup] at h
      exact finish_enforced _ _ _ h
  | declareRel name heading keys tuples =>
    unfold perform at h
    cases hdec : addDeclareRel cat name heading keys tuples with
    | error err => simp [hdec] at h
    | ok cat' =>
      simp [hdec] at h
      exact finish_enforced _ _ _ h
  | typeDef decl =>
    unfold perform at h
    cases hty : addType cat decl with
    | error err => simp [hty] at h
    | ok cat' =>
      simp [hty] at h
      exact finish_enforced _ _ _ h
  | view name body =>
    unfold perform at h
    cases hview : addView cat name body with
    | error err => simp [hview] at h
    | ok cat' =>
      simp [hview] at h
      exact finish_enforced _ _ _ h
  | index spec =>
    unfold perform at h
    cases hix : addIndex cat spec with
    | error err => simp [hix] at h
    | ok cat' =>
      simp [hix] at h
      exact finish_enforced _ _ _ h
  | constraint name pred =>
    unfold perform at h
    cases hc : addConstraint cat name pred with
    | error err => simp [hc] at h
    | ok cat' =>
      simp [hc] at h
      exact finish_enforced _ _ _ h
  | drop kind name =>
    unfold perform at h
    cases hdrop : dropAct cat kind name with
    | error err => simp [hdrop] at h
    | ok cat' =>
      simp [hdrop] at h
      exact finish_enforced _ _ _ h
  | rename src dst =>
    unfold perform at h
    cases hren : renameRel cat src dst with
    | error err => simp [hren] at h
    | ok cat' =>
      simp [hren] at h
      exact finish_enforced _ _ _ h
  | userVersion version =>
    unfold perform at h
    cases hneg : decide (version < 0) with
    | true => simp [hneg] at h
    | false =>
      simp [hneg] at h
      exact finish_enforced _ _ _ h

theorem step_err_eq (db db' : Database) (act : Act) (e : RelError)
    (h : step db act = .err db' e) : db' = db := by
  unfold step at h
  cases htxn : db.txn with
  | none =>
    simp [htxn] at h
    cases h
    rename_i hdb _
    exact hdb.symm
  | some cat =>
    simp [htxn] at h
    cases hperform : perform cat act with
    | ok cat' => simp [hperform] at h
    | error err =>
      simp [hperform] at h
      cases h
      rename_i hdb _
      exact hdb.symm

theorem step_keeps_committed (db db' : Database) (act : Act)
    (h : step db act = .ok db' ()) : db'.committed = db.committed := by
  unfold step at h
  cases htxn : db.txn with
  | none => simp [htxn] at h
  | some cat =>
    simp [htxn] at h
    cases hperform : perform cat act with
    | error err => simp [hperform] at h
    | ok cat' =>
      simp [hperform] at h
      cases h
      rfl

theorem step_ok_enforced (db db' : Database) (act : Act)
    (h : step db act = .ok db' ()) :
    ∃ cat, db'.txn = some cat ∧ enforce cat cat.inclusions = .ok () := by
  unfold step at h
  cases htxn : db.txn with
  | none => simp [htxn] at h
  | some cat =>
    simp [htxn] at h
    cases hperform : perform cat act with
    | error err => simp [hperform] at h
    | ok cat' =>
      simp [hperform] at h
      cases h
      exact ⟨cat', rfl, perform_enforced cat cat' act hperform⟩

theorem step_preserves_open (db db' : Database) (act : Act) (cat : Catalog)
    (hopen : db.txn = some cat) (h : step db act = .ok db' ()) :
    ∃ cat', db'.txn = some cat' := by
  unfold step at h
  simp [hopen] at h
  cases hperform : perform cat act with
  | error err => simp [hperform] at h
  | ok cat' =>
    simp [hperform] at h
    cases h
    exact ⟨cat', rfl⟩

theorem steps_cons_ok (db db1 : Database) (act : Act) (acts : List Act)
    (h : step db act = .ok db1 ()) : steps db (act :: acts) = steps db1 acts := by
  simp [steps, h]

theorem steps_cons_err (db db' : Database) (act : Act) (acts : List Act) (e : RelError)
    (h : step db act = .err db' e) : steps db (act :: acts) = .err db' e := by
  simp [steps, h]

theorem steps_preserves_open (db db' : Database) (acts : List Act) (cat : Catalog)
    (hopen : db.txn = some cat) (h : steps db acts = .ok db' ()) :
    ∃ cat', db'.txn = some cat' := by
  induction acts generalizing db cat with
  | nil =>
    simp [steps] at h
    cases h
    exact ⟨cat, hopen⟩
  | cons act acts ih =>
    unfold steps at h
    cases hstep : step db act with
    | err db1 e => simp [hstep] at h
    | ok db1 _ =>
      simp [hstep] at h
      obtain ⟨cat1, h1⟩ := step_preserves_open db db1 act cat hopen hstep
      exact ih db1 cat1 h1 h

theorem begin_busy (db : Database) (cat : Catalog) (h : db.txn = some cat) :
    beginTxn db = .err db .busy := by
  simp [beginTxn, h]

theorem commit_publishes (db : Database) (cat : Catalog) (h : db.txn = some cat) :
    commitTxn db = .ok { committed := cat, txn := none } () := by
  simp [commitTxn, h]

theorem rollback_restores (db : Database) (cat : Catalog) (h : db.txn = some cat) :
    rollbackTxn db = .ok { committed := db.committed, txn := none } () := by
  simp [rollbackTxn, h]

theorem script_err_eq (db db' : Database) (acts : List Act) (e : RelError)
    (h : script db acts = .err db' e) : db' = db := by
  unfold script at h
  cases htxn : db.txn with
  | some cat =>
    simp [htxn] at h
    cases h
    rename_i hdb _
    exact hdb.symm
  | none =>
    simp [htxn] at h
    cases hsteps : steps { db with txn := some db.committed } acts with
    | err _ err =>
      simp [hsteps] at h
      cases h
      rename_i hdb _
      exact hdb.symm
    | ok db1 _ =>
      have ⟨_, hopen⟩ :=
        steps_preserves_open { db with txn := some db.committed } db1 acts db.committed rfl hsteps
      simp [hsteps, commitTxn, hopen] at h

theorem transaction_err_restores (db : Database) (body : Database → Status Unit)
    (db1 : Database) (e : RelError) (h : db.txn = none)
    (hb : body { db with txn := some db.committed } = .err db1 e) :
    transaction db body = .err db e := by
  simp [transaction, h, hb]

theorem transaction_ok_commits (db : Database) (body : Database → Status Unit)
    (db1 : Database) (cat : Catalog) (h : db.txn = none)
    (hb : body { db with txn := some db.committed } = .ok db1 ())
    (hc : db1.txn = some cat) :
    transaction db body = .ok { committed := cat, txn := none } () := by
  simp [transaction, h, hb, commitTxn, hc]

theorem step_hides_from_durable (db db' : Database) (act : Act)
    (h : step db act = .ok db' ()) : db'.durable = db.durable := by
  simp [durable_committed, step_keeps_committed db db' act h]

/-!
The same boundaries as `tests/acid.rs`: a failed statement restores itself,
autocommit restores the whole script, an open transaction keeps the prefix,
and a crash keeps only `committed`.
-/

private def idCity : Heading :=
  { attrs := [("id", intTy), ("city", textTy)] }

private def pidH : Heading :=
  { attrs := [("pid", intTy)] }

private def childH : Heading :=
  { attrs := [("id", intTy), ("pid", intTy)] }

private def sRow (i : Int) (city : String) : List Value :=
  [.int i, .text city]

private def seedRows : List (List Value) :=
  [sRow 1 "a", sRow 2 "b"]

private def declareS : Act :=
  .declare "S" idCity ["id"] seedRows

private def litS (rows : List (Int × String)) : RelExpr :=
  .literal (some idCity) (rows.map fun (i, city) =>
    [("id", .lit (.int i)), ("city", .lit (.text city))])

private def ins (rows : List (Int × String)) : Act :=
  .write [.insert "S" (litS rows)]

private def setAllId (value : Scalar) : Act :=
  .write [.update "S" (.lit true) [("id", value)]]

private def fk : Inclusion where
  name := "fk"
  child := "C"
  childAttrs := ["pid"]
  parent := "P"
  parentAttrs := ["pid"]

private def saved (db : Database) (name : String) : List (List Value) :=
  match db.durable.db.get name with
  | some v => v.body.tuples
  | none => []

private def seen (db : Database) (name : String) : List (List Value) :=
  match db.current.db.get name with
  | some v => v.body.tuples
  | none => []

private def present (db : Database) (name : String) : Bool :=
  (db.durable.db.get name).isSome

private def constrained (db : Database) (name : String) : Bool :=
  db.durable.inclusions.any fun c => c.name == name

private def isKey : Status Unit → Bool
  | .err _ (.constraint msg) => msg == "duplicate key"
  | _ => false

private def isInclusion : Status Unit → Bool
  | .err _ (.constraint msg) => "inclusion".isPrefixOf msg
  | _ => false

private def isArithSt : Status Unit → Bool
  | .err _ (.arithmetic _) => true
  | _ => false

private def isBusy : Status Unit → Bool
  | .err _ .busy => true
  | _ => false

private def dbOf : Status Unit → Database
  | .ok db _ => db
  | .err db _ => db

private def collide : Act :=
  .write [.insert "S" (litS [(3, "c"), (1, "z")])]

private def divId : Act :=
  setAllId (.bin .div (.attr "id") (.bin .sub (.attr "id") (.lit (.int 1))))

private def keepCity : Act :=
  .write [.update "S" (.cmp (.attr "id") .eq (.lit (.int 1))) [("city", .lit (.text "kept"))]]

private def moveTwo : Act :=
  .write [.update "S" (.cmp (.attr "id") .eq (.lit (.int 2))) [("city", .lit (.text "moved"))]]

private def badChild : Act :=
  .write [.assign "C" (.literal (some childH) [[("id", .lit (.int 7)), ("pid", .lit (.int 9))]])]

private def breakBoth : Act :=
  .write
    [ .delete "P" (.cmp (.attr "pid") .eq (.lit (.int 1)))
    , .insert "C" (.literal (some childH) [[("id", .lit (.int 2)), ("pid", .lit (.int 2))]]) ]

private def broken : Inclusion where
  name := "broken"
  child := "C"
  childAttrs := ["pid"]
  parent := "Q"
  parentAttrs := ["pid"]

private def seeded : Database :=
  match script Database.empty [declareS] with
  | .ok db _ => db
  | .err db _ => db

private def linked : Database :=
  match script Database.empty
      [ .declare "P" pidH ["pid"] [[.int 1]]
      , .declare "C" childH ["id"] [[.int 1, .int 1]]
      , .inclusion fk ] with
  | .ok db _ => db
  | .err db _ => db

#guard saved seeded "S" == seedRows

#guard (seeded.txn.isNone)

#guard isKey (script seeded [collide]) && saved (dbOf (script seeded [collide])) "S" == seedRows

#guard isKey (script seeded [setAllId (.lit (.int 1))])

#guard isArithSt (script seeded [divId]) && saved (dbOf (script seeded [divId])) "S" == seedRows

#guard
  match script seeded [ins [(4, "d")], ins [(1, "z")]] with
  | .err db _ => saved db "S" == seedRows
  | _ => false

#guard
  match beginTxn seeded with
  | .ok opened _ =>
    match steps opened [ins [(4, "d")], ins [(5, "e"), (4, "no")]] with
    | .err kept _ =>
      seen kept "S" == seedRows ++ [sRow 4 "d"] &&
      saved kept "S" == seedRows &&
      match steps kept [setAllId (.lit (.int 1))] with
      | .err still _ =>
        seen still "S" == seedRows ++ [sRow 4 "d"] &&
        match rollbackTxn still with
        | .ok back _ => saved back "S" == seedRows && seen back "S" == seedRows
        | _ => false
      | _ => false
    | _ => false
  | _ => false

#guard
  match beginTxn seeded with
  | .ok opened _ => isBusy (beginTxn opened)
  | _ => false

#guard
  match beginTxn seeded with
  | .ok opened _ =>
    match step opened (ins [(9, "z")]) with
    | .ok dirty _ =>
      seen dirty "S" == seedRows ++ [sRow 9 "z"] &&
      saved dirty "S" == seedRows &&
      saved (crash dirty) "S" == seedRows &&
      (crash dirty).txn.isNone
    | _ => false
  | _ => false

#guard
  match script seeded [keepCity, ins [(3, "c")]] with
  | .ok db _ =>
    saved (crash db) "S" == [sRow 1 "kept", sRow 2 "b", sRow 3 "c"] &&
    (crash db).txn.isNone
  | _ => false

#guard
  match transaction seeded fun opened =>
      match steps opened [ins [(9, "z")], moveTwo] with
      | .ok db' _ => .err db' (.type "stop")
      | .err db' e => .err db' e with
  | .err db _ => saved db "S" == seedRows
  | _ => false

#guard
  match transaction seeded fun opened =>
      match step opened (ins [(4, "d")]) with
      | .err db' e => .err db' e
      | .ok db1 _ =>
        match step db1 (setAllId (.lit (.int 1))) with
        | .ok db2 _ => .ok db2 ()
        | .err db2 _ => .ok db2 () with
  | .ok db _ => saved db "S" == seedRows ++ [sRow 4 "d"]
  | _ => false

#guard saved linked "P" == [[.int 1]] && saved linked "C" == [[.int 1, .int 1]] &&
  constrained linked "fk"

#guard
  match script linked [badChild] with
  | .err db _ => isInclusion (script linked [badChild]) &&
      saved db "P" == [[.int 1]] && saved db "C" == [[.int 1, .int 1]]
  | _ => false

#guard
  match script linked [breakBoth] with
  | .err db _ => isInclusion (script linked [breakBoth]) &&
      saved db "P" == [[.int 1]] && saved db "C" == [[.int 1, .int 1]] &&
      constrained db "fk"
  | _ => false

#guard
  match script linked [.declare "Q" pidH ["pid"] [], .inclusion broken] with
  | .err db _ => isInclusion (script linked [.declare "Q" pidH ["pid"] [], .inclusion broken]) &&
      !present db "Q" && !constrained db "broken" && constrained db "fk" &&
      saved db "C" == [[.int 1, .int 1]]
  | _ => false

#guard
  match script Database.empty [.declare "R" pidH ["pid"] [[.int 1], [.int 1]]] with
  | .err db _ => isKey (script Database.empty [.declare "R" pidH ["pid"] [[.int 1], [.int 1]]]) &&
      !present db "R"
  | _ => false

private def kvH : Heading :=
  { attrs := [("k", intTy), ("v", intTy)] }

#guard
  match script Database.empty
      [.declareRel "R" kvH [["k"], ["v"]] [[.int 1, .int 10], [.int 2, .int 10]]] with
  | .err db _ => isKey (script Database.empty
      [.declareRel "R" kvH [["k"], ["v"]] [[.int 1, .int 10], [.int 2, .int 10]]]) &&
      !present db "R"
  | _ => false

#guard
  match script seeded [.view "V" (.var "S")] with
  | .ok db _ =>
    match script db [.write [.assign "S" (.union (.var "S") (.var "V"))]] with
    | .ok db2 _ => saved db2 "S" == seedRows
    | _ => false
  | _ => false

#guard
  match script Database.empty [.view "V" (.var "V")] with
  | .err _ (.type _) => true
  | _ => false

#guard
  match script seeded [.constraint "c" (.relCmp (.var "S") .eq .dum)] with
  | .err db _ => saved db "S" == seedRows && db.durable.preds.isEmpty
  | _ => false

#guard
  match script seeded [.constraint "c" (.relCmp (.var "S") .eq (.var "S"))] with
  | .ok db _ => db.durable.preds.any fun p => p.1 == "c"
  | _ => false

#guard
  match script linked
      [.index { name := "p_pid", rel := "P", attrs := ["pid"], sort := true }] with
  | .ok db _ => isInclusion (script db [badChild])
  | _ => false

end Algebra

end Web.Rel
