/-
The rels database handle.

There is no operating-system file. `image` is the working `Format` image and
`durable` is what `crash` reloads. A commit writes the catalog text with
`commitSnapshot`. `SyncMode.full` copies that image to `durable` immediately.
`normal` does so after `checkpointFrames` commits. `off` waits for `sync`,
`checkpoint`, or `close`. An in-memory tree answers `CHECK DATABASE`. It is
not the page layout.
-/

import Web.Persist.Script
import Web.Persist.Format

namespace Web.Rel.Engine

open Web.Rel.Algebra
open Web.Persist.Format

/-- When a commit is copied onto `durable`. -/
inductive SyncMode where
  | full
  | normal
  | off
  deriving BEq, Repr

/-- Options recorded on the store. Nothing here touches an operating-system file. -/
structure OpenOptions where
  create : Bool := false
  readOnly : Bool := false
  pageSize : Nat := 4096
  sync : SyncMode := .full
  fuel : Nat := 10000000
  sortMemory : Nat := 16777216
  hashMemory : Nat := 33554432
  overlaySpill : Nat := 67108864
  checkpointFrames : Nat := 1024
  bufferPages : Nat := 16384
  busyTimeout : Nat := 0
  allowSymlink : Bool := false
  allowInsecure : Bool := false
  deriving Repr

inductive Outcome where
  | ack (rowsWritten : Nat)
  | relation (rel : Relation)
  deriving BEq

/-- A statement saved with the schema version it was parsed against. Names are resolved at execute. -/
structure Prepared where
  schemaVersion : Nat
  statement : Statement
  paramCount : Nat

structure Cursor where
  heading : Heading
  tuples : List (List Value)
  index : Nat := 0

def Cursor.pull (c : Cursor) : Option (List Value) × Cursor :=
  match c.tuples[c.index]? with
  | none => (none, c)
  | some row => (some row, { c with index := c.index + 1 })

structure Store where
  db : Database
  image : Image
  durable : Image
  sync : SyncMode
  fuel : Nat
  hashMemory : Nat
  overlaySpill : Nat
  sortMemory : Nat
  checkpointFrames : Nat
  frames : Nat
  readOnly : Bool
  cancelled : Bool
  spilled : Nat
  closed : Bool
  opts : OpenOptions
  plans : List (String × Prepared) := []
  plansSchema : Nat := 0

abbrev Ran (α : Type) := Store × Except RelError α

def snapshotError : FormatError → RelError
  | .corruption message => .corrupted message
  | .type message => .type message
  | .wrongEndian => .corrupted "wrong endian"
  | .unsupportedVersion found => .unsupported s!"version {found}"

def pageSizeOf (main : ByteArray) : Option Nat :=
  if main.size < 16 then none
  else
    let b0 := (main.get! 12).toNat
    let b1 := (main.get! 13).toNat
    let b2 := (main.get! 14).toNat
    let b3 := (main.get! 15).toNat
    some (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216)

def checkOpts (opts : OpenOptions) : Except RelError Unit := do
  if !allowedPage opts.pageSize then
    .error (.type "page size must be 4096, 8192, 16384, or 32768")
  else if opts.fuel == 0 || opts.fuel > 1099511627776 then
    .error (.limits "fuel")
  else if opts.sortMemory == 0 || opts.sortMemory > 1073741824 then
    .error (.limits "memory")
  else if opts.hashMemory == 0 || opts.hashMemory > 1073741824 then
    .error (.limits "memory")
  else if opts.overlaySpill == 0 || opts.overlaySpill > 1073741824 then
    .error (.limits "memory")
  else if opts.bufferPages == 0 then
    .error (.limits "memory")
  else
    pure ()

def recordsOf (cat : Catalog) : List (String × List UInt8) :=
  [ ("catalog", (printCatalog cat).toByteArray.toList)
  , ("user_version", (toString cat.userVersion).toByteArray.toList) ]

def readable : Statement → Bool
  | .query _ | .check | .explain _ => true
  | _ => false

def targetOf : Write → String
  | .assign name _ | .insert name _ | .delete name _ | .update name _ _ => name

def actOf : Statement → Option Act
  | .typeDef decl => some (.typeDef decl)
  | .rel name heading keys => some (.declareRel name heading keys [])
  | .view name body => some (.view name body)
  | .index spec => some (.index spec)
  | .constraint name pred => some (.constraint name pred)
  | .drop kind name => some (.drop kind name)
  | .rename src dst => some (.rename src dst)
  | .userVersion version => some (.userVersion version)
  | .writes writes => some (.write writes)
  | .check | .explain _ | .query _ => none

def utf8Of (bytes : List UInt8) : Except RelError String :=
  match String.fromUTF8? bytes.toByteArray with
  | some text => pure text
  | none => .error (.corrupted "snapshot is not UTF-8")

def parseVersion (text : String) : Except RelError Int :=
  match text.toList with
  | [] => .error (.corrupted "user_version")
  | '-' :: cs =>
    match String.toNat? (String.ofList cs) with
    | some n => pure (-Int.ofNat n)
    | none => .error (.corrupted "user_version")
  | _ =>
    match text.toNat? with
    | some n => pure (Int.ofNat n)
    | none => .error (.corrupted "user_version")

def replay (text : String) : Except RelError Catalog := do
  let stmts ← parseScript text
  stmts.foldlM (fun cat stmt =>
    match actOf stmt with
    | none => pure cat
    | some act => perform cat act) Catalog.empty

def catalogOf (records : List (String × List UInt8)) : Except RelError Catalog := do
  if records.isEmpty then pure Catalog.empty else
  match records.find? (fun pair => pair.1 == "catalog") with
  | none => .error (.corrupted "catalog record is missing")
  | some (_, bytes) =>
    let cat ← replay (← utf8Of bytes)
    match records.find? (fun pair => pair.1 == "user_version") with
    | none => pure cat
    | some (_, raw) =>
      let version ← parseVersion (← utf8Of raw)
      pure { cat with userVersion := version }

def settle (image : Image) : Except RelError Image :=
  match recover image with
  | .ok image => pure image
  | .error err => .error (snapshotError err)

def loadStore (opts : OpenOptions) (image : Image) : Except RelError Store := do
  if opts.readOnly && image.wal.size != 0 then .error .needsRecovery else
  let records ← match readSnapshot image with
    | .ok records => pure records
    | .error err => .error (snapshotError err)
  let cat ← catalogOf records
  pure {
    db := { committed := cat, txn := none }
    image
    durable := image
    sync := opts.sync
    fuel := opts.fuel
    hashMemory := opts.hashMemory
    overlaySpill := opts.overlaySpill
    sortMemory := opts.sortMemory
    checkpointFrames := opts.checkpointFrames
    frames := 0
    readOnly := opts.readOnly
    cancelled := false
    spilled := 0
    closed := false
    opts
  }

def openStore (opts : OpenOptions) (file : Option Image) : Except RelError Store := do
  let () ← checkOpts opts
  match opts.create, file with
  | true, some _ => .error (.type "database file exists")
  | true, none =>
    match fresh opts.pageSize with
    | .error err => .error (snapshotError err)
    | .ok image => loadStore opts image
  | false, none => .error (.type "database file is missing")
  | false, some image =>
    match pageSizeOf image.main with
    | none => .error (.corrupted "header is truncated")
    | some size =>
      if size != opts.pageSize then .error (.type "page size")
      else loadStore opts image

def finishSync (store : Store) (image : Image) : Except RelError Store := do
  match store.sync with
  | .full =>
    let clean ← settle image
    pure { store with image := clean, durable := clean, frames := 0 }
  | .off =>
    pure { store with image }
  | .normal =>
    let frames := store.frames + 1
    if frames ≥ store.checkpointFrames then
      let clean ← settle image
      pure { store with image := clean, durable := clean, frames := 0 }
    else
      pure { store with image, frames }

/-- Snapshot first. A snapshot error leaves the open transaction in place. -/
def commit (store : Store) : Except RelError Store := do
  if store.closed then .error (.unsupported "closed")
  else if store.readOnly then .error (.unsupported "read-only")
  else
    match store.db.txn with
    | none => .error (.type "no transaction is open")
    | some cat =>
      match commitSnapshot store.image (recordsOf cat) with
      | .error err => .error (snapshotError err)
      | .ok image =>
        let store ← finishSync store image
        match commitTxn store.db with
        | .ok db _ => pure { store with db }
        | .err _ err => .error err

def begin (store : Store) : Except RelError Store := do
  if store.closed then .error (.unsupported "closed")
  else if store.cancelled then .error .aborted
  else
    match beginTxn store.db with
    | .err _ err => .error err
    | .ok db _ => pure { store with db }

def rollback (store : Store) : Except RelError Store := do
  if store.closed then .error (.unsupported "closed") else
  match rollbackTxn store.db with
  | .err _ err => .error err
  | .ok db _ => pure { store with db }

def crash (store : Store) : Except RelError Store := do
  let records ← match readSnapshot store.durable with
    | .ok records => pure records
    | .error err => .error (snapshotError err)
  let cat ← catalogOf records
  pure { store with
    db := { committed := cat, txn := none }
    image := store.durable
    frames := 0
    cancelled := false
    closed := false
    spilled := 0
    plans := []
    plansSchema := 0 }

def sync (store : Store) : Except RelError Store := do
  if store.closed then .error (.unsupported "closed")
  else if store.readOnly then .error (.unsupported "read-only")
  else
    let clean ← settle store.image
    pure { store with image := clean, durable := clean, frames := 0 }

def checkpoint (store : Store) : Except RelError Store :=
  sync store

def close (store : Store) : Except RelError Store := do
  if store.closed then .error (.unsupported "closed")
  else if store.readOnly then pure { store with closed := true }
  else
    let clean ← settle store.image
    pure { store with image := clean, durable := clean, frames := 0, closed := true }

def backup (store : Store) : Except RelError Image := do
  if store.closed then .error (.unsupported "closed")
  else if store.readOnly then .error (.unsupported "read-only")
  else pure { main := store.durable.main, wal := ByteArray.empty }

def dump (store : Store) : String :=
  printCatalog store.db.current

def cancel (store : Store) : Store :=
  { store with cancelled := true }

def clearCancel (store : Store) : Store :=
  { store with cancelled := false }

def enumFrom {α : Type} (index : Nat) : List α → List (Nat × α)
  | [] => []
  | item :: rest => (index, item) :: enumFrom (index + 1) rest

structure ParamScan where
  maxIndex : Option Nat := none
  names : List String := []
  deriving Inhabited

def noParams : ParamScan := { maxIndex := none, names := [] }

def ParamScan.merge (left right : ParamScan) : ParamScan :=
  let maxIndex := match left.maxIndex, right.maxIndex with
    | none, index => index
    | some index, none => some index
    | some leftIndex, some rightIndex => some (max leftIndex rightIndex)
  let names := right.names.foldl (fun acc name =>
    if acc.contains name then acc else acc ++ [name]) left.names
  { maxIndex, names }

def scans (items : List ParamScan) : ParamScan :=
  items.foldl (fun acc item => acc.merge item) noParams

def bindMap (scan : ParamScan) : List (String × Nat) :=
  let base := match scan.maxIndex with
    | none => 0
    | some index => index + 1
  (enumFrom 0 scan.names).map fun (index, name) => (name, base + index)

def counted (scan : ParamScan) : Nat :=
  match scan.maxIndex with
  | none => scan.names.length
  | some index => index + 1 + scan.names.length

mutual

def scanScalar : Scalar → ParamScan
  | .attr _ | .attrQ _ _ | .lit _ => noParams
  | .param index => { maxIndex := some index }
  | .paramName name => { names := [name] }
  | .neg arg | .the arg | .selector _ arg => scanScalar arg
  | .bin _ left right => (scanScalar left).merge (scanScalar right)
  | .ite cond then_ else_ => scans [scanBool cond, scanScalar then_, scanScalar else_]
  | .cast arg _ => scanScalar arg
  | .construct _ _ _ fields => scanNamed fields
  | .case_ scrutinee arms => (scanScalar scrutinee).merge (scans (arms.map scanArm))
  | .tupleLit fields => scanNamed fields
  | .rel body => scanRel body

termination_by e => sizeOf e

def scanNamed : List (String × Scalar) → ParamScan
  | [] => noParams
  | (_, scalar) :: rest => (scanScalar scalar).merge (scanNamed rest)

termination_by xs => sizeOf xs

def scanArm : CaseArm → ParamScan
  | .scalar _ guard body =>
    let base := match guard with
      | some pred => scanBool pred
      | none => noParams
    base.merge (scanScalar body)
  | .bool _ guard body =>
    let base := match guard with
      | some pred => scanBool pred
      | none => noParams
    base.merge (scanBool body)

termination_by e => sizeOf e

def scanAgg : Agg → ParamScan
  | .count _ => noParams
  | .sum _ arg _ | .min _ arg _ | .max _ arg _ | .and _ arg | .or _ arg => scanScalar arg

termination_by e => sizeOf e

def scanExtend : List (String × TypeRef × Scalar) → ParamScan
  | [] => noParams
  | (_, _, scalar) :: rest => (scanScalar scalar).merge (scanExtend rest)

termination_by xs => sizeOf xs

def scanRel : RelExpr → ParamScan
  | .var _ | .dee | .dum | .current => noParams
  | .literal _ rows =>
    rows.foldl (fun acc row => acc.merge (scanNamed row)) noParams
  | .letIn _ value body => (scanRel value).merge (scanRel body)
  | .project input _ | .rename input _ | .group input _ _ | .ungroup input _
  | .wrap input _ _ | .unwrap input _ => scanRel input
  | .restrict input pred => (scanRel input).merge (scanBool pred)
  | .join left right | .times left right | .union left right | .minus left right
  | .intersect left right | .matching left right | .notMatching left right =>
    (scanRel left).merge (scanRel right)
  | .extend input items =>
    (scanRel input).merge (scanExtend items)
  | .summarize input _ aggs =>
    (scanRel input).merge (scans (aggs.map scanAgg))
  | .top input from_ to_ _ _ =>
    scans [scanRel input, scanScalar from_, scanScalar to_]

termination_by e => sizeOf e

def scanBool : BoolExpr → ParamScan
  | .lit _ => noParams
  | .not pred => scanBool pred
  | .and left right | .or left right => (scanBool left).merge (scanBool right)
  | .cmp left _ right | .startsWith left right => (scanScalar left).merge (scanScalar right)
  | .relCmp left _ right => (scanRel left).merge (scanRel right)
  | .exists_ body => scanRel body
  | .is_ scrutinee _ _ _ => scanScalar scrutinee
  | .case_ scrutinee arms => (scanScalar scrutinee).merge (scans (arms.map scanArm))

termination_by e => sizeOf e

def scanWrite : Write → ParamScan
  | .assign _ expr | .insert _ expr => scanRel expr
  | .delete _ pred => scanBool pred
  | .update _ pred sets => (scanBool pred).merge (scanNamed sets)

def scanDecl : TypeDecl → ParamScan
  | .possrep _ _ constraint | .union _ _ _ constraint =>
    match constraint with
    | some pred => scanBool pred
    | none => noParams

def scanStatement : Statement → ParamScan
  | .typeDef decl => scanDecl decl
  | .rel _ _ _ | .index _ | .drop _ _ | .rename _ _ | .userVersion _ | .check => noParams
  | .view _ body | .query body => scanRel body
  | .constraint _ pred => scanBool pred
  | .explain inner => scanStatement inner
  | .writes writes => scans (writes.map scanWrite)

termination_by e => sizeOf e

end

def lookupParam (table : List (String × Nat)) (name : String) : Scalar :=
  match table.find? (fun pair => pair.1 == name) with
  | some (_, index) => .param index
  | none => .paramName name

mutual

def rewriteScalar (table : List (String × Nat)) : Scalar → Scalar
  | .attr name => .attr name
  | .attrQ qual name => .attrQ qual name
  | .lit value => .lit value
  | .param index => .param index
  | .paramName name => lookupParam table name
  | .neg arg => .neg (rewriteScalar table arg)
  | .bin op left right => .bin op (rewriteScalar table left) (rewriteScalar table right)
  | .ite cond then_ else_ =>
    .ite (rewriteBool table cond) (rewriteScalar table then_) (rewriteScalar table else_)
  | .selector ty arg => .selector ty (rewriteScalar table arg)
  | .the arg => .the (rewriteScalar table arg)
  | .cast arg ty => .cast (rewriteScalar table arg) ty
  | .construct ty args variant fields =>
    .construct ty args variant (rewriteNamed table fields)
  | .case_ scrutinee arms =>
    .case_ (rewriteScalar table scrutinee) (arms.map (rewriteArm table))
  | .tupleLit fields => .tupleLit (rewriteNamed table fields)
  | .rel body => .rel (rewriteRel table body)

termination_by e => sizeOf e

def rewriteNamed (table : List (String × Nat)) :
    List (String × Scalar) → List (String × Scalar)
  | [] => []
  | (name, scalar) :: rest => (name, rewriteScalar table scalar) :: rewriteNamed table rest

termination_by xs => sizeOf xs

def rewriteArm (table : List (String × Nat)) : CaseArm → CaseArm
  | .scalar pat guard body =>
    let guard := match guard with
      | none => none
      | some pred => some (rewriteBool table pred)
    .scalar pat guard (rewriteScalar table body)
  | .bool pat guard body =>
    let guard := match guard with
      | none => none
      | some pred => some (rewriteBool table pred)
    .bool pat guard (rewriteBool table body)

termination_by e => sizeOf e

def rewriteAgg (table : List (String × Nat)) : Agg → Agg
  | .count name => .count name
  | .sum name arg ty => .sum name (rewriteScalar table arg) ty
  | .min name arg ty => .min name (rewriteScalar table arg) ty
  | .max name arg ty => .max name (rewriteScalar table arg) ty
  | .and name arg => .and name (rewriteScalar table arg)
  | .or name arg => .or name (rewriteScalar table arg)

termination_by e => sizeOf e

def rewriteExtend (table : List (String × Nat)) :
    List (String × TypeRef × Scalar) → List (String × TypeRef × Scalar)
  | [] => []
  | (name, ty, scalar) :: rest =>
    (name, ty, rewriteScalar table scalar) :: rewriteExtend table rest

termination_by xs => sizeOf xs

def rewriteRel (table : List (String × Nat)) : RelExpr → RelExpr
  | .var name => .var name
  | .dee => .dee
  | .dum => .dum
  | .current => .current
  | .literal heading rows =>
    .literal heading (rows.map fun row => rewriteNamed table row)
  | .letIn name value body =>
    .letIn name (rewriteRel table value) (rewriteRel table body)
  | .project input cols => .project (rewriteRel table input) cols
  | .rename input pairs => .rename (rewriteRel table input) pairs
  | .restrict input pred => .restrict (rewriteRel table input) (rewriteBool table pred)
  | .join left right => .join (rewriteRel table left) (rewriteRel table right)
  | .times left right => .times (rewriteRel table left) (rewriteRel table right)
  | .union left right => .union (rewriteRel table left) (rewriteRel table right)
  | .minus left right => .minus (rewriteRel table left) (rewriteRel table right)
  | .intersect left right => .intersect (rewriteRel table left) (rewriteRel table right)
  | .matching left right => .matching (rewriteRel table left) (rewriteRel table right)
  | .notMatching left right =>
    .notMatching (rewriteRel table left) (rewriteRel table right)
  | .extend input items =>
    .extend (rewriteRel table input) (rewriteExtend table items)
  | .summarize input byAttrs aggs =>
    .summarize (rewriteRel table input) byAttrs (aggs.map (rewriteAgg table))
  | .group input cols asName => .group (rewriteRel table input) cols asName
  | .ungroup input attr => .ungroup (rewriteRel table input) attr
  | .wrap input cols asName => .wrap (rewriteRel table input) cols asName
  | .unwrap input attr => .unwrap (rewriteRel table input) attr
  | .top input from_ to_ byAttrs ord =>
    .top (rewriteRel table input) (rewriteScalar table from_) (rewriteScalar table to_)
      byAttrs ord

termination_by e => sizeOf e

def rewriteBool (table : List (String × Nat)) : BoolExpr → BoolExpr
  | .lit value => .lit value
  | .not pred => .not (rewriteBool table pred)
  | .and left right => .and (rewriteBool table left) (rewriteBool table right)
  | .or left right => .or (rewriteBool table left) (rewriteBool table right)
  | .cmp left op right => .cmp (rewriteScalar table left) op (rewriteScalar table right)
  | .relCmp left op right => .relCmp (rewriteRel table left) op (rewriteRel table right)
  | .exists_ body => .exists_ (rewriteRel table body)
  | .startsWith left right =>
    .startsWith (rewriteScalar table left) (rewriteScalar table right)
  | .is_ scrutinee ty args variant =>
    .is_ (rewriteScalar table scrutinee) ty args variant
  | .case_ scrutinee arms =>
    .case_ (rewriteScalar table scrutinee) (arms.map (rewriteArm table))

termination_by e => sizeOf e

def rewriteWrite (table : List (String × Nat)) : Write → Write
  | .assign name expr => .assign name (rewriteRel table expr)
  | .insert name expr => .insert name (rewriteRel table expr)
  | .delete name pred => .delete name (rewriteBool table pred)
  | .update name pred sets => .update name (rewriteBool table pred) (rewriteNamed table sets)

def rewriteDecl (table : List (String × Nat)) : TypeDecl → TypeDecl
  | .possrep name rep constraint =>
    let constraint := match constraint with
      | none => none
      | some pred => some (rewriteBool table pred)
    .possrep name rep constraint
  | .union name params variants constraint =>
    let constraint := match constraint with
      | none => none
      | some pred => some (rewriteBool table pred)
    .union name params variants constraint

def rewriteStatement (table : List (String × Nat)) : Statement → Statement
  | .typeDef decl => .typeDef (rewriteDecl table decl)
  | .rel name heading keys => .rel name heading keys
  | .view name body => .view name (rewriteRel table body)
  | .index spec => .index spec
  | .constraint name pred => .constraint name (rewriteBool table pred)
  | .drop kind name => .drop kind name
  | .rename src dst => .rename src dst
  | .userVersion version => .userVersion version
  | .check => .check
  | .explain inner => .explain (rewriteStatement table inner)
  | .writes writes => .writes (writes.map (rewriteWrite table))
  | .query expr => .query (rewriteRel table expr)

termination_by e => sizeOf e

end

def assignStatement (stmt : Statement) : Statement × Nat :=
  let scan := scanStatement stmt
  (rewriteStatement (bindMap scan) stmt, counted scan)

mutual

def substScalar (params : List Value) (scalar : Scalar) : Except RelError Scalar := do
  match scalar with
  | .attr name => pure (.attr name)
  | .attrQ qual name => pure (.attrQ qual name)
  | .lit value => pure (.lit value)
  | .param index =>
    match params[index]? with
    | some value => pure (.lit value)
    | none => .error (.type "parameter count does not match")
  | .paramName _ => .error (.type "parameter")
  | .neg arg => pure (.neg (← substScalar params arg))
  | .bin op left right => pure (.bin op (← substScalar params left) (← substScalar params right))
  | .ite cond then_ else_ =>
    pure (.ite (← substBool params cond) (← substScalar params then_) (← substScalar params else_))
  | .selector ty arg => pure (.selector ty (← substScalar params arg))
  | .the arg => pure (.the (← substScalar params arg))
  | .cast arg ty => pure (.cast (← substScalar params arg) ty)
  | .construct ty args variant fields =>
    pure (.construct ty args variant (← substNamed params fields))
  | .case_ scrutinee arms =>
    pure (.case_ (← substScalar params scrutinee) (← arms.mapM (substArm params)))
  | .tupleLit fields => pure (.tupleLit (← substNamed params fields))
  | .rel body => pure (.rel (← substRel params body))

termination_by sizeOf scalar

def substNamed (params : List Value) :
    List (String × Scalar) → Except RelError (List (String × Scalar))
  | [] => pure []
  | (name, scalar) :: rest => do
    pure ((name, ← substScalar params scalar) :: (← substNamed params rest))

termination_by xs => sizeOf xs

def substArm (params : List Value) : CaseArm → Except RelError CaseArm
  | .scalar pat guard body => do
    let guard ← match guard with
      | none => pure none
      | some pred => pure (some (← substBool params pred))
    pure (.scalar pat guard (← substScalar params body))
  | .bool pat guard body => do
    let guard ← match guard with
      | none => pure none
      | some pred => pure (some (← substBool params pred))
    pure (.bool pat guard (← substBool params body))

termination_by e => sizeOf e

def substAgg (params : List Value) : Agg → Except RelError Agg
  | .count name => pure (.count name)
  | .sum name arg ty => do pure (.sum name (← substScalar params arg) ty)
  | .min name arg ty => do pure (.min name (← substScalar params arg) ty)
  | .max name arg ty => do pure (.max name (← substScalar params arg) ty)
  | .and name arg => do pure (.and name (← substScalar params arg))
  | .or name arg => do pure (.or name (← substScalar params arg))

termination_by e => sizeOf e

def substExtend (params : List Value) :
    List (String × TypeRef × Scalar) → Except RelError (List (String × TypeRef × Scalar))
  | [] => pure []
  | (name, ty, scalar) :: rest => do
    pure ((name, ty, ← substScalar params scalar) :: (← substExtend params rest))

termination_by xs => sizeOf xs

def substRel (params : List Value) (expr : RelExpr) : Except RelError RelExpr := do
  match expr with
  | .var name => pure (.var name)
  | .dee => pure .dee
  | .dum => pure .dum
  | .current => pure .current
  | .literal heading rows =>
    let rows ← rows.mapM fun row => substNamed params row
    pure (.literal heading rows)
  | .letIn name value body =>
    pure (.letIn name (← substRel params value) (← substRel params body))
  | .project input cols => pure (.project (← substRel params input) cols)
  | .rename input pairs => pure (.rename (← substRel params input) pairs)
  | .restrict input pred => pure (.restrict (← substRel params input) (← substBool params pred))
  | .join left right => pure (.join (← substRel params left) (← substRel params right))
  | .times left right => pure (.times (← substRel params left) (← substRel params right))
  | .union left right => pure (.union (← substRel params left) (← substRel params right))
  | .minus left right => pure (.minus (← substRel params left) (← substRel params right))
  | .intersect left right => pure (.intersect (← substRel params left) (← substRel params right))
  | .matching left right => pure (.matching (← substRel params left) (← substRel params right))
  | .notMatching left right =>
    pure (.notMatching (← substRel params left) (← substRel params right))
  | .extend input items =>
    pure (.extend (← substRel params input) (← substExtend params items))
  | .summarize input byAttrs aggs =>
    pure (.summarize (← substRel params input) byAttrs (← aggs.mapM (substAgg params)))
  | .group input cols asName => pure (.group (← substRel params input) cols asName)
  | .ungroup input attr => pure (.ungroup (← substRel params input) attr)
  | .wrap input cols asName => pure (.wrap (← substRel params input) cols asName)
  | .unwrap input attr => pure (.unwrap (← substRel params input) attr)
  | .top input from_ to_ byAttrs ord =>
    pure (.top (← substRel params input) (← substScalar params from_)
      (← substScalar params to_) byAttrs ord)

termination_by sizeOf expr

def substBool (params : List Value) (pred : BoolExpr) : Except RelError BoolExpr := do
  match pred with
  | .lit value => pure (.lit value)
  | .not pred => pure (.not (← substBool params pred))
  | .and left right => pure (.and (← substBool params left) (← substBool params right))
  | .or left right => pure (.or (← substBool params left) (← substBool params right))
  | .cmp left op right =>
    pure (.cmp (← substScalar params left) op (← substScalar params right))
  | .relCmp left op right =>
    pure (.relCmp (← substRel params left) op (← substRel params right))
  | .exists_ body => pure (.exists_ (← substRel params body))
  | .startsWith left right =>
    pure (.startsWith (← substScalar params left) (← substScalar params right))
  | .is_ scrutinee ty args variant =>
    pure (.is_ (← substScalar params scrutinee) ty args variant)
  | .case_ scrutinee arms =>
    pure (.case_ (← substScalar params scrutinee) (← arms.mapM (substArm params)))

termination_by sizeOf pred

def substWrite (params : List Value) : Write → Except RelError Write
  | .assign name expr => do pure (.assign name (← substRel params expr))
  | .insert name expr => do pure (.insert name (← substRel params expr))
  | .delete name pred => do pure (.delete name (← substBool params pred))
  | .update name pred sets => do
    pure (.update name (← substBool params pred) (← substNamed params sets))

def substDecl (params : List Value) : TypeDecl → Except RelError TypeDecl
  | .possrep name rep constraint => do
    let constraint ← match constraint with
      | none => pure none
      | some pred => pure (some (← substBool params pred))
    pure (.possrep name rep constraint)
  | .union name params' variants constraint => do
    let constraint ← match constraint with
      | none => pure none
      | some pred => pure (some (← substBool params pred))
    pure (.union name params' variants constraint)

def substStatement (params : List Value) : Statement → Except RelError Statement
  | .typeDef decl => do pure (.typeDef (← substDecl params decl))
  | .rel name heading keys => pure (.rel name heading keys)
  | .view name body => do pure (.view name (← substRel params body))
  | .index spec => pure (.index spec)
  | .constraint name pred => do pure (.constraint name (← substBool params pred))
  | .drop kind name => pure (.drop kind name)
  | .rename src dst => pure (.rename src dst)
  | .userVersion version => pure (.userVersion version)
  | .check => pure .check
  | .explain inner => do pure (.explain (← substStatement params inner))
  | .writes writes => do pure (.writes (← writes.mapM (substWrite params)))
  | .query expr => do pure (.query (← substRel params expr))

termination_by e => sizeOf e

end

def projectKey (heading : Heading) (key : List String) (row : List Value) : Option (List Value) :=
  key.foldlM (fun acc name =>
    match heading.find? name with
    | none => none
    | some (index, _) =>
      match row[index]? with
      | none => none
      | some value => some (acc ++ [value])) []

def sameKey (heading : Heading) (key : List String) (left right : List Value) : Bool :=
  match projectKey heading key left, projectKey heading key right with
  | some leftKey, some rightKey => leftKey == rightKey
  | _, _ => false

def dropMatch (heading : Heading) (key : List String) (row : List Value) :
    List (List Value) → Option (List (List Value))
  | [] => none
  | head :: tail =>
    if sameKey heading key row head then some tail
    else
      match dropMatch heading key row tail with
      | some rest => some (head :: rest)
      | none => none

/-- A clustered-key change counts as two. A change under the same key counts as one. -/
def countLists (heading : Heading) (key : List String) :
    List (List Value) → List (List Value) → Nat
  | [], added => added.length
  | removed :: rest, added =>
    match dropMatch heading key removed added with
    | some left => 1 + countLists heading key rest left
    | none => 1 + countLists heading key rest added

def rowsOf (before after : Db) (names : List String) : Nat :=
  names.foldl (fun acc name =>
    match before.get name, after.get name with
    | some old, some new =>
      let removed := old.body.tuples.filter fun row => !new.body.tuples.contains row
      let added := new.body.tuples.filter fun row => !old.body.tuples.contains row
      acc + countLists old.body.heading old.key removed added
    | none, some new => acc + new.body.tuples.length
    | some old, none => acc + old.body.tuples.length
    | none, none => acc) 0

mutual

def valueBytes : Value → Nat
  | .bool _ => 1
  | .int _ => 8
  | .text text => text.utf8ByteSize
  | .bytes data => data.size
  | .dec _ _ _ => 16
  | .nominal _ value => valueBytes value + 1
  | .sum _ _ _ fields => namedBytes fields + 1
  | .tuple slots => namedBytes slots
  | .relation _ rows => rowBytes rows

def namedBytes : List (String × Value) → Nat
  | [] => 0
  | (_, value) :: rest => valueBytes value + namedBytes rest

def valueList : List Value → Nat
  | [] => 0
  | value :: rest => valueBytes value + valueList rest

def rowBytes : List (List Value) → Nat
  | [] => 0
  | row :: rest => valueList row + rowBytes rest

end

def relBytes (rel : Relation) : Nat :=
  rel.tuples.foldl (fun acc row => acc + valueList row) 0

def admit (store : Store) (bytes tuples : Nat) : Except RelError Nat :=
  if bytes > store.hashMemory + store.overlaySpill then .error (.limits "memory")
  else if tuples > store.fuel then .error (.limits "fuel")
  else if bytes > store.hashMemory then pure (store.spilled + 1)
  else pure store.spilled

def textOf (text : String) : Value :=
  .text text

def intOf (n : Nat) : Value :=
  .int (Int.ofNat n)

def tyOf : String → TypeRef
  | "Int" => intTy
  | "Bool" => boolTy
  | "Bytes" => bytesTy
  | _ => textTy

def fieldKind (params : List String) : TypeRef → String
  | .relation _ => "relation"
  | .tuple _ => "tuple"
  | .named name [] => if params.contains name then "param" else "scalar"
  | .named _ (_ :: _) => "scalar"

/-- System catalog shape. `root_page` of a user relation is its declaration ordinal, not a tree page. -/
def sysSpec : List (String × List (String × String) × List String) := [
  ("sys.Relations", [("name", "Text"), ("rel_id", "Int"), ("kind", "Text"), ("root_page", "Int")], ["name"]),
  ("sys.Attributes", [("rel_name", "Text"), ("name", "Text"), ("type_name", "Text"), ("ordinal", "Int")], ["rel_name", "name"]),
  ("sys.ScalarTypes", [("name", "Text"), ("type_id", "Int"), ("rep", "Text"), ("arity", "Int"), ("template", "Text"), ("precision", "Int"), ("scale", "Int")], ["name"]),
  ("sys.TypeConstraints", [("type_name", "Text"), ("bound", "Bytes"), ("src", "Text")], ["type_name"]),
  ("sys.Keys", [("rel_name", "Text"), ("key_name", "Text"), ("clustered", "Bool"), ("position", "Int")], ["rel_name", "key_name"]),
  ("sys.KeyAttrs", [("rel_name", "Text"), ("key_name", "Text"), ("position", "Int"), ("attr_name", "Text")], ["rel_name", "key_name", "position"]),
  ("sys.Indexes", [("name", "Text"), ("index_id", "Int"), ("rel_name", "Text"), ("root_page", "Int"), ("unique", "Bool"), ("clustered", "Bool"), ("sort", "Bool")], ["name"]),
  ("sys.IndexAttrs", [("index_name", "Text"), ("position", "Int"), ("attr_name", "Text")], ["index_name", "position"]),
  ("sys.Constraints", [("name", "Text"), ("constraint_id", "Int"), ("bound", "Bytes"), ("src", "Text")], ["name"]),
  ("sys.Views", [("name", "Text"), ("bound", "Bytes"), ("src", "Text")], ["name"]),
  ("sys.Variants", [("type_name", "Text"), ("variant_name", "Text"), ("ordinal", "Int")], ["type_name", "variant_name"]),
  ("sys.VariantFields", [("type_name", "Text"), ("variant_name", "Text"), ("position", "Int"), ("field_name", "Text"), ("field_type", "Text"), ("field_kind", "Text")], ["type_name", "variant_name", "position"]),
  ("sys.TypeParams", [("type_name", "Text"), ("position", "Int"), ("param_name", "Text")], ["type_name", "position"]),
  ("sys.TypeArgs", [("type_name", "Text"), ("position", "Int"), ("arg_type", "Text")], ["type_name", "position"])
]

def scalarRow (name rep : String) (id arity precision scale : Nat) (template : String) : List Value :=
  [textOf name, intOf id, textOf rep, intOf arity, textOf template, intOf precision, intOf scale]

def relationRows (cat : Catalog) : List (List Value) :=
  let sys := (enumFrom 0 sysSpec).map fun (index, spec) =>
    [textOf spec.1, intOf (index + 1), textOf "system", intOf 0]
  let count := cat.db.vars.length
  let user := (enumFrom 0 cat.db.vars).map fun (index, pair) =>
    [textOf pair.1, intOf (100 + (count - index)), textOf "base", intOf (count - index)]
  let views := (enumFrom 0 cat.views).map fun (index, pair) =>
    [textOf pair.1, intOf (20000 + index + 1), textOf "view", intOf 0]
  sys ++ user ++ views

def attributeRows (cat : Catalog) : List (List Value) :=
  let sys := sysSpec.foldl (fun acc (name, attrs, _) =>
    acc ++ (enumFrom 0 attrs).map fun (index, pair) =>
      [textOf name, textOf pair.1, textOf pair.2, intOf index]) []
  let user := cat.db.vars.foldl (fun acc (name, stored) =>
    acc ++ (enumFrom 0 stored.body.heading.attrs).map fun (index, pair) =>
      [textOf name, textOf pair.1, textOf (printType pair.2), intOf index]) []
  sys ++ user

def typeRows (cat : Catalog) : List (List Value) :=
  let builtin := [
    scalarRow "Bool" "bool" 1 0 0 0 "",
    scalarRow "Int" "int" 2 0 0 0 "",
    scalarRow "Text" "text" 3 0 0 0 "",
    scalarRow "Bytes" "bytes" 4 0 0 0 "",
    scalarRow "Option" "union" 10 1 0 0 ""
  ]
  let user := (enumFrom 0 cat.types.reverse).map fun (index, decl) =>
    match decl with
    | .possrep name rep _ => scalarRow name (printType rep) (100 + index) 0 0 0 ""
    | .union name params _ _ =>
      scalarRow name "union" (100 + index) params.length 0 0
        (if params.isEmpty then "" else name)
  builtin ++ user

def typeConstraintRows (cat : Catalog) : List (List Value) :=
  cat.types.filterMap fun decl =>
    match decl with
    | .possrep name _ (some pred) | .union name _ _ (some pred) =>
      let src := printBool pred
      some [textOf name, .bytes src.toByteArray, textOf src]
    | _ => none

def keyBundle (rel : String) (keys : List (List String)) :
    List (List Value) × List (List Value) :=
  (enumFrom 0 keys).foldl (fun (keyRows, attrRows) (index, names) =>
    let keyName := s!"{rel}_key_{index}"
    let keyRow := [textOf rel, textOf keyName, .bool (index == 0), intOf index]
    let attrs := (enumFrom 0 names).map fun (position, attr) =>
      [textOf rel, textOf keyName, intOf position, textOf attr]
    (keyRows ++ [keyRow], attrRows ++ attrs)) ([], [])

def keyRows (cat : Catalog) : List (List Value) :=
  let sys := sysSpec.foldl (fun acc (name, _, key) => acc ++ (keyBundle name [key]).1) []
  let user := cat.db.vars.foldl (fun acc (name, stored) =>
    acc ++ (keyBundle name (keySets stored)).1) []
  sys ++ user

def keyAttrRows (cat : Catalog) : List (List Value) :=
  let sys := sysSpec.foldl (fun acc (name, _, key) => acc ++ (keyBundle name [key]).2) []
  let user := cat.db.vars.foldl (fun acc (name, stored) =>
    acc ++ (keyBundle name (keySets stored)).2) []
  sys ++ user

def indexRows (cat : Catalog) : List (List Value) :=
  let sys := (enumFrom 0 sysSpec).map fun (index, spec) =>
    [textOf s!"{spec.1}_key_0", intOf (index + 1), textOf spec.1, intOf 0,
      .bool true, .bool true, .bool false]
  let user := (enumFrom 0 cat.indexes).map fun (index, info) =>
    [textOf info.spec.name, intOf (100 + index), textOf info.spec.rel, intOf 0,
      .bool info.spec.distinct, .bool false, .bool info.spec.sort]
  sys ++ user

def indexAttrRows (cat : Catalog) : List (List Value) :=
  let sys := sysSpec.foldl (fun acc (name, _, key) =>
    acc ++ (enumFrom 0 key).map fun (position, attr) =>
      [textOf s!"{name}_key_0", intOf position, textOf attr]) []
  let user := cat.indexes.foldl (fun acc info =>
    acc ++ (enumFrom 0 info.spec.attrs).map fun (position, attr) =>
      [textOf info.spec.name, intOf position, textOf attr]) []
  sys ++ user

def constraintText (constraint : Inclusion) : String :=
  s!"{constraint.child} \{{joinS ", " constraint.childAttrs}} SUBSET_OF {constraint.parent} \{{joinS ", " constraint.parentAttrs}}"

def constraintRows (cat : Catalog) : List (List Value) :=
  let inclusions := (enumFrom 0 cat.inclusions).map fun (index, constraint) =>
    let src := constraintText constraint
    [textOf constraint.name, intOf (index + 1), .bytes src.toByteArray, textOf src]
  let base := cat.inclusions.length
  let preds := (enumFrom 0 cat.preds).map fun (index, pair) =>
    let src := printBool pair.2
    [textOf pair.1, intOf (base + index + 1), .bytes src.toByteArray, textOf src]
  inclusions ++ preds

def viewRows (cat : Catalog) : List (List Value) :=
  cat.views.map fun (name, body) =>
    let src := printRel body
    [textOf name, .bytes src.toByteArray, textOf src]

def variantRows (cat : Catalog) : List (List Value) :=
  let opt := [[textOf "Option", textOf "None", intOf 0], [textOf "Option", textOf "Some", intOf 1]]
  let user := cat.types.foldl (fun acc decl =>
    match decl with
    | .union name _ variants _ =>
      acc ++ (enumFrom 0 variants).map fun (index, variant) =>
        [textOf name, textOf variant.name, intOf index]
    | _ => acc) []
  opt ++ user

def variantFieldRows (cat : Catalog) : List (List Value) :=
  let opt := [[textOf "Option", textOf "Some", intOf 0, textOf "value", textOf "T", textOf "param"]]
  let user := cat.types.foldl (fun acc decl =>
    match decl with
    | .union name params variants _ =>
      acc ++ variants.foldl (fun acc variant =>
        acc ++ (enumFrom 0 variant.fields).map fun (position, field) =>
          [textOf name, textOf variant.name, intOf position, textOf field.1,
            textOf (printType field.2), textOf (fieldKind params field.2)]) acc
    | _ => acc) []
  opt ++ user

def typeParamRows (cat : Catalog) : List (List Value) :=
  let opt := [[textOf "Option", intOf 0, textOf "T"]]
  let user := cat.types.foldl (fun acc decl =>
    match decl with
    | .union name params _ _ =>
      acc ++ (enumFrom 0 params).map fun (position, param) =>
        [textOf name, intOf position, textOf param]
    | _ => acc) []
  opt ++ user

def sysBody (cat : Catalog) : String → List (List Value)
  | "sys.Relations" => relationRows cat
  | "sys.Attributes" => attributeRows cat
  | "sys.ScalarTypes" => typeRows cat
  | "sys.TypeConstraints" => typeConstraintRows cat
  | "sys.Keys" => keyRows cat
  | "sys.KeyAttrs" => keyAttrRows cat
  | "sys.Indexes" => indexRows cat
  | "sys.IndexAttrs" => indexAttrRows cat
  | "sys.Constraints" => constraintRows cat
  | "sys.Views" => viewRows cat
  | "sys.Variants" => variantRows cat
  | "sys.VariantFields" => variantFieldRows cat
  | "sys.TypeParams" => typeParamRows cat
  | "sys.TypeArgs" => []
  | _ => []

def putSys (db : Db) (name : String) (attrs : List (String × TypeRef)) (key : List String)
    (rows : List (List Value)) : Except RelError Db := do
  let body ← Relation.tryNew { attrs := attrs } rows
  pure (db.set name { body := body, key := key })

/-- System relvars are visible to a query and are not written back. -/
def overlay (cat : Catalog) : Except RelError Db :=
  sysSpec.foldlM (fun db (name, attrs, key) =>
    putSys db name (attrs.map fun pair => (pair.1, tyOf pair.2)) key (sysBody cat name)) cat.db

def checkHeading : Heading :=
  { attrs := [("kind", textTy), ("detail", textTy)] }

def explainHeading : Heading :=
  { attrs := [("step", intTy), ("kind", textTy), ("operator", textTy),
      ("detail", textTy), ("est_rows", intTy)] }

def checkRow (kind detail : String) : List Value :=
  [textOf kind, textOf detail]

def planRow (step : Nat) (op detail : String) (est : Nat) : List Value :=
  [intOf step, textOf "logical", textOf op, textOf detail, intOf est]

def projected (stored : RelVar) (attrs : List String) : List (List Value) :=
  match keyOrds stored.body.heading attrs with
  | .error _ => []
  | .ok ords =>
    stored.body.tuples.filterMap fun row =>
      match takeIdx row ords with
      | .ok key => some key
      | .error _ => none

def fanFaults (name : String) (keys : List (List Value)) : List (List Value) :=
  if (lowFanout (treeOf keys)).isEmpty then []
  else [checkRow "low fanout" s!"{name} page 0: low fanout"]

def distinctFault (cat : Catalog) (info : IndexInfo) : List (List Value) :=
  if !info.spec.distinct then []
  else
    match cat.db.get info.spec.rel with
    | none => [checkRow "structural" s!"index `{info.spec.name}`"]
    | some stored =>
      match groupCounts stored.body.heading info.spec.attrs stored.body.tuples with
      | .ok groups =>
        if groups == info.groups then []
        else [checkRow "structural" s!"distinct `{info.spec.name}`"]
      | .error _ => [checkRow "structural" s!"distinct `{info.spec.name}`"]

def inclusionFault (cat : Catalog) (constraint : Inclusion) : List (List Value) :=
  let covered := cat.indexes.any fun info =>
    info.spec.rel == constraint.parent &&
      (info.spec.attrs.isPrefixOf constraint.parentAttrs ||
        constraint.parentAttrs.isPrefixOf info.spec.attrs)
  if covered then [] else [checkRow "sequential inclusion" constraint.name]

def predFault (cat : Catalog) (name : String) (pred : BoolExpr) : List (List Value) :=
  match holdsPred cat pred with
  | .ok true => []
  | .ok false => [checkRow "constraint" name]
  | .error _ => [checkRow "structural" name]

def checkDatabase (cat : Catalog) : Except RelError Relation := do
  let rels := cat.db.vars.foldl (fun acc (name, stored) =>
    match keyOrds stored.body.heading stored.key with
    | .error _ => acc ++ [checkRow "structural" name]
    | .ok _ => acc ++ fanFaults name (projected stored stored.key)) []
  let indexes := cat.indexes.foldl (fun acc info =>
    match cat.db.get info.spec.rel with
    | none => acc ++ [checkRow "structural" s!"index `{info.spec.name}`"]
    | some stored => acc ++ fanFaults info.spec.name (projected stored info.spec.attrs)) []
  let distincts := cat.indexes.foldl (fun acc info => acc ++ distinctFault cat info) []
  let inclusions := cat.inclusions.foldl (fun acc constraint =>
    acc ++ inclusionFault cat constraint) []
  let preds := cat.preds.foldl (fun acc (name, pred) => acc ++ predFault cat name pred) []
  Relation.tryNew checkHeading (rels ++ indexes ++ distincts ++ inclusions ++ preds)

def explainGo (db : Db) (step : Nat) (expr : RelExpr) : Nat × List (List Value) :=
  match expr with
  | .var name =>
    let est := match db.get name with
      | some stored => stored.body.tuples.length
      | none => 0
    (step + 1, [planRow step "Var" name est])
  | .dee => (step + 1, [planRow step "Dee" "" 1])
  | .dum => (step + 1, [planRow step "Dum" "" 0])
  | .current => (step + 1, [planRow step "Tuple" "" 0])
  | .literal _ rows => (step + 1, [planRow step "Literal" "" rows.length])
  | .letIn name value body =>
    let (afterValue, valueRows) := explainGo db (step + 1) value
    let (afterBody, bodyRows) := explainGo db afterValue body
    (afterBody, planRow step "With" name 0 :: valueRows ++ bodyRows)
  | .project input _ =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Project" "" 0 :: rows)
  | .rename input _ =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Rename" "" 0 :: rows)
  | .restrict input _ =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Restrict" "" 0 :: rows)
  | .join left right =>
    let (afterLeft, leftRows) := explainGo db (step + 1) left
    let (afterRight, rightRows) := explainGo db afterLeft right
    (afterRight, planRow step "Join" "" 0 :: leftRows ++ rightRows)
  | .times left right =>
    let (afterLeft, leftRows) := explainGo db (step + 1) left
    let (afterRight, rightRows) := explainGo db afterLeft right
    (afterRight, planRow step "Times" "" 0 :: leftRows ++ rightRows)
  | .union left right =>
    let (afterLeft, leftRows) := explainGo db (step + 1) left
    let (afterRight, rightRows) := explainGo db afterLeft right
    (afterRight, planRow step "Union" "" 0 :: leftRows ++ rightRows)
  | .minus left right =>
    let (afterLeft, leftRows) := explainGo db (step + 1) left
    let (afterRight, rightRows) := explainGo db afterLeft right
    (afterRight, planRow step "Minus" "" 0 :: leftRows ++ rightRows)
  | .intersect left right =>
    let (afterLeft, leftRows) := explainGo db (step + 1) left
    let (afterRight, rightRows) := explainGo db afterLeft right
    (afterRight, planRow step "Intersect" "" 0 :: leftRows ++ rightRows)
  | .matching left right =>
    let (afterLeft, leftRows) := explainGo db (step + 1) left
    let (afterRight, rightRows) := explainGo db afterLeft right
    (afterRight, planRow step "Matching" "" 0 :: leftRows ++ rightRows)
  | .notMatching left right =>
    let (afterLeft, leftRows) := explainGo db (step + 1) left
    let (afterRight, rightRows) := explainGo db afterLeft right
    (afterRight, planRow step "NotMatching" "" 0 :: leftRows ++ rightRows)
  | .extend input _ =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Extend" "" 0 :: rows)
  | .summarize input _ _ =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Summarize" "" 0 :: rows)
  | .group input _ asName =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Group" asName 0 :: rows)
  | .ungroup input attr =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Ungroup" attr 0 :: rows)
  | .wrap input _ asName =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Wrap" asName 0 :: rows)
  | .unwrap input attr =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Unwrap" attr 0 :: rows)
  | .top input _ _ _ _ =>
    let (next, rows) := explainGo db (step + 1) input
    (next, planRow step "Top" "" 0 :: rows)
termination_by sizeOf expr

def explainWrite (db : Db) (step : Nat) : Write → Nat × List (List Value)
  | .assign name expr =>
    let (next, rows) := explainGo db (step + 1) expr
    (next, planRow step "Assign" name 0 :: rows)
  | .insert name expr =>
    let (next, rows) := explainGo db (step + 1) expr
    (next, planRow step "Insert" name 0 :: rows)
  | .delete name _ => (step + 1, [planRow step "Delete" name 0])
  | .update name _ _ => (step + 1, [planRow step "Update" name 0])

def explainWrites (db : Db) (step : Nat) : List Write → List (List Value)
  | [] => []
  | write :: rest =>
    let (next, rows) := explainWrite db step write
    rows ++ explainWrites db next rest

def explainStatement (cat : Catalog) : Statement → Except RelError Relation
  | .query expr => do
    let expr ← inlineRel cat.views [] expr
    Relation.tryNew explainHeading (explainGo cat.db 0 expr).2
  | .writes writes =>
    Relation.tryNew explainHeading (explainWrites cat.db 0 writes)
  | _ => .error (.unsupported "explain")

def evalQuery (store : Store) (params : List Value) (expr : RelExpr) :
    Except RelError (Relation × Nat) := do
  let cat := store.db.current
  let expr ← inlineRel cat.views [] expr
  let expr ← substRel params expr
  let db ← overlay cat
  let rel ← runIn db cat.types expr
  let spilled ← admit store (relBytes rel) rel.tuples.length
  pure (rel, spilled)

def bodyBytes (db : Db) (names : List String) : Nat :=
  names.foldl (fun acc name =>
    acc + match db.get name with
      | some stored => relBytes stored.body
      | none => 0) 0

def bodyTuples (db : Db) (names : List String) : Nat :=
  names.foldl (fun acc name =>
    acc + match db.get name with
      | some stored => stored.body.tuples.length
      | none => 0) 0

def applyRead (store : Store) (params : List Value) (stmt : Statement) :
    Except RelError (Store × Outcome) := do
  if store.cancelled then .error .aborted
  else if store.closed then .error (.unsupported "closed")
  else
    let (stmt, _) := assignStatement stmt
    match stmt with
    | .query expr =>
      let (rel, spilled) ← evalQuery store params expr
      pure ({ store with spilled }, .relation rel)
    | .check =>
      pure (store, .relation (← checkDatabase store.db.current))
    | .explain inner =>
      pure (store, .relation (← explainStatement store.db.current inner))
    | _ => .error (.unsupported "read-only")

def applyStmt (store : Store) (params : List Value) (stmt : Statement) :
    Except RelError (Store × Outcome) := do
  if store.cancelled then .error .aborted
  else if store.closed then .error (.unsupported "closed")
  else if store.db.txn.isNone then .error (.type "no transaction is open")
  else
    let (stmt, _) := assignStatement stmt
    match stmt with
    | .query expr =>
      let (rel, spilled) ← evalQuery store params expr
      pure ({ store with spilled }, .relation rel)
    | .check =>
      pure (store, .relation (← checkDatabase store.db.current))
    | .explain inner =>
      pure (store, .relation (← explainStatement store.db.current inner))
    | other =>
      if store.readOnly then .error (.unsupported "read-only") else
      let other ← substStatement params other
      match actOf other with
      | none => .error (.type "statement")
      | some act =>
        let before := store.db.current.db
        match step store.db act with
        | .err _ err => .error err
        | .ok db _ =>
          let after := db.current.db
          let names := match other with
            | .writes writes => writes.map targetOf
            | _ => []
          let spilled ← admit store (bodyBytes after names) (bodyTuples after names)
          pure ({ store with db, spilled }, .ack (rowsOf before after names))

def runOpen (store : Store) (params : List Value) (stmts : List Statement)
    (acc : List Outcome) : Ran (List Outcome) :=
  match stmts with
  | [] => (store, .ok acc.reverse)
  | stmt :: rest =>
    match applyStmt store params stmt with
    | .error err => (store, .error err)
    | .ok (store, outcome) => runOpen store params rest (outcome :: acc)

def runRead (store : Store) (params : List Value) (stmts : List Statement)
    (acc : List Outcome) : Ran (List Outcome) :=
  match stmts with
  | [] => (store, .ok acc.reverse)
  | stmt :: rest =>
    match applyRead store params stmt with
    | .error err => (store, .error err)
    | .ok (store, outcome) => runRead store params rest (outcome :: acc)

def runAuto (original : Store) (params : List Value) (stmts : List Statement) :
    Ran (List Outcome) :=
  if original.closed then (original, .error (.unsupported "closed"))
  else if original.cancelled then (original, .error .aborted)
  else if original.readOnly && stmts.any fun stmt => !readable stmt then
    (original, .error (.unsupported "read-only"))
  else if original.readOnly then
    runRead original params stmts []
  else
    match beginTxn original.db with
    | .err _ err => (original, .error err)
    | .ok db _ =>
      let opened := { original with db }
      match runOpen opened params stmts [] with
      | (_, .error err) => (original, .error err)
      | (store, .ok outcomes) =>
        match commit store with
        | .ok store => (store, .ok outcomes)
        | .error err => (store, .error err)

def executeRaw (store : Store) (stmts : List Statement) (params : List Value) :
    Ran (List Outcome) :=
  match store.db.txn with
  | some _ =>
    if store.readOnly && stmts.any fun stmt => !readable stmt then
      (store, .error (.unsupported "read-only"))
    else if store.closed then
      (store, .error (.unsupported "closed"))
    else
      runOpen store params stmts []
  | none => runAuto store params stmts

def executeScript (store : Store) (src : String) (params : List Value) :
    Ran (List Outcome) :=
  match parseScript src with
  | .error err => (store, .error err)
  | .ok stmts => executeRaw store stmts params

def prepare (store : Store) (src : String) : Except RelError (Store × Prepared) := do
  if store.closed then .error (.unsupported "closed") else
  match parseScript src with
  | .error err => .error err
  | .ok [stmt] =>
    match stmt with
    | .explain _ => .error (.unsupported "explain")
    | _ =>
      let version := store.db.current.schemaVersion
      let (statement, paramCount) := assignStatement stmt
      let prepared : Prepared := { schemaVersion := version, statement, paramCount }
      let plans := if store.plansSchema == version then store.plans else []
      let plans :=
        if plans.any fun pair => pair.1 == src then plans
        else
          let plans := plans ++ [(src, prepared)]
          if plans.length > 16 then plans.drop 1 else plans
      pure ({ store with plans, plansSchema := version }, prepared)
  | .ok _ => .error (.type "prepare expects one statement")

def executePrepared (store : Store) (prepared : Prepared) (params : List Value) : Ran Outcome :=
  if store.closed then (store, .error (.unsupported "closed"))
  else if store.db.current.schemaVersion != prepared.schemaVersion then
    (store, .error .schemaChanged)
  else if params.length != prepared.paramCount then
    (store, .error (.type "parameter count does not match"))
  else
    match executeRaw store [prepared.statement] params with
    | (store, .ok [outcome]) => (store, .ok outcome)
    | (store, .ok _) => (store, .error (.type "prepare"))
    | (store, .error err) => (store, .error err)

def query (store : Store) (src : String) (params : List Value := []) : Ran Cursor :=
  match executeScript store src params with
  | (store, .ok [.relation rel]) =>
    (store, .ok { heading := rel.heading, tuples := rel.tuples })
  | (store, .ok _) => (store, .error (.type "query"))
  | (store, .error err) => (store, .error err)

private def seedScript : String :=
  "RELATION S { sno INT, city TEXT } { KEY { sno } }; INSERT S RELATION { sno INT, city TEXT } { TUPLE { sno 1, city \"London\" } };"

private def opened (mode : SyncMode) : Except RelError Store :=
  openStore { create := true, sync := mode } none

#guard
  match fresh 4096 with
  | .ok image =>
    let payload := "S".toByteArray.toList
    match commitSnapshot image [("catalog", payload)] with
    | .ok image =>
      match readSnapshot image with
      | .ok [("catalog", got)] => got == payload
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (_, .ok [.ack 0, .ack 1]) => true
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match crash store with
      | .ok store =>
        match executeScript store "S;" [] with
        | (_, .error (.type _)) => true
        | _ => false
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .full with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match crash store with
      | .ok store =>
        match executeScript store "S;" [] with
        | (_, .ok [.relation rel]) => rel.tuples == [[.int 1, .text "London"]]
        | _ => false
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match executeScript store "S := S UNION S;" [] with
      | (_, .ok [.ack 0]) => true
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match executeScript store "INSERT S RELATION { sno INT, city TEXT } { TUPLE { sno 1, city \"Paris\" } };" [] with
      | (store, .error (.constraint "duplicate key")) =>
        match executeScript store "S;" [] with
        | (_, .ok [.relation rel]) => rel.tuples.length == 1
        | _ => false
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match executeScript store "UPDATE S ( sno := 1 / 0 );" [] with
      | (_, .error (.arithmetic "division by zero")) => true
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match executeScript store "sys.Relations;" [] with
      | (_, .ok [.relation rel]) =>
        rel.tuples.contains [textOf "S", intOf 101, textOf "base", intOf 1]
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match executeScript store "EXPLAIN S;" [] with
      | (_, .ok [.relation rel]) => rel.heading.attrs.length == 5 && !rel.tuples.isEmpty
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match executeScript store "CHECK DATABASE;" [] with
      | (_, .ok [.relation rel]) => rel.tuples.isEmpty
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store
        "RELATION P { pid INT } { KEY { pid } }; RELATION C { cid INT, pid INT } { KEY { cid } }; INSERT P RELATION { pid INT } { TUPLE { pid 1 } }; INSERT C RELATION { cid INT, pid INT } { TUPLE { cid 1, pid 1 } }; CONSTRAINT fk C { pid } SUBSET_OF P { pid }; CHECK DATABASE;" [] with
    | (_, .ok outcomes) =>
      match outcomes.getLast? with
      | some (.relation rel) =>
        rel.tuples.contains [textOf "sequential inclusion", textOf "fk"]
      | _ => false
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match executeScript store seedScript [] with
    | (store, .ok _) =>
      match prepare store "S;" with
      | .ok (store, prepared) =>
        match executeScript store "RELATION T { n INT } { KEY { n } };" [] with
        | (store, .ok _) =>
          match executePrepared store prepared [] with
          | (_, .error .schemaChanged) => true
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

#guard
  match openStore { create := true, readOnly := true } none with
  | .ok store =>
    match executeScript store seedScript [] with
    | (_, .error (.unsupported "read-only")) => true
    | _ => false
  | _ => false

#guard
  match opened .off with
  | .ok store =>
    match begin store with
    | .ok store =>
      match begin store with
      | .error .busy => true
      | _ => false
    | _ => false
  | _ => false

#guard
  match openStore { create := false, readOnly := true }
      (some { main := blank.main, wal := "x".toByteArray }) with
  | .error .needsRecovery => true
  | _ => false

end Engine

end Web.Rel
