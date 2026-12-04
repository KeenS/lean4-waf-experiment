/-
The relation algebra, following rels.

A relation is a set of tuples under a heading. A heading is a set of
attribute name and type pairs: equality compares names and types, and
attribute order is not part of it. There is no SQL `NULL` and no bag
semantics. `UNION` drops duplicate tuples. `INSERT` is a write, and it
rejects a key that is already present, even when the whole tuple matches.
Assignment of `name UNION expr` or `name MINUS expr`, where `name` is that
relvar, is the idempotent update. Any other assignment replaces the relvar.
A multiple assignment evaluates every right-hand side against the catalog
from before the statement, then installs every left-hand side, or installs
nothing if any arm fails.

This is the reference interpreter. Pages and the write-ahead log live in
`Format`; this file evaluates expressions. Integers are `i64`. Text and
byte order are unsigned UTF-8 bytes. A value is a boolean, an integer,
text, bytes, a decimal, a possrep, a sum, a tuple, or a relation.
-/

namespace Web.Rel.Algebra

inductive RelError where
  | type (message : String)
  | arithmetic (message : String)
  | constraint (message : String)
  | depth
  | busy
  | limits (kind : String)
  | tupleTooLarge (bytes : Nat)
  | parseAt (line col : Nat) (message : String)
  | schemaChanged
  | aborted
  | needsRecovery
  | corrupted (message : String)
  | unsupported (message : String)
  deriving BEq, Repr, Inhabited

inductive TypeRef where
  | named (name : String) (args : List TypeRef)
  | relation (attrs : List (String × TypeRef))
  | tuple (attrs : List (String × TypeRef))
  deriving BEq, Repr

def boolTy : TypeRef := .named "Bool" []

def intTy : TypeRef := .named "Int" []

def textTy : TypeRef := .named "Text" []

def bytesTy : TypeRef := .named "Bytes" []

def decTy (precision scale : Nat) : TypeRef :=
  .named s!"Dec({precision},{scale})" []

structure Heading where
  attrs : List (String × TypeRef)
  deriving BEq, Repr

/-- The empty heading of `DEE` and `DUM`. -/
def Heading.empty : Heading where
  attrs := []

def Heading.find? (h : Heading) (name : String) : Option (Nat × TypeRef) :=
  let rec go (i : Nat) : List (String × TypeRef) → Option (Nat × TypeRef)
    | [] => none
    | (n, ty) :: rest => if n == name then some (i, ty) else go (i + 1) rest
  go 0 h.attrs

/-- Duplicate attribute names are a type error. Declaration order is the ordinal order. -/
def headingOf (attrs : List (String × TypeRef)) : Except RelError Heading :=
  let rec go (seen : List String) : List (String × TypeRef) → Except RelError Unit
    | [] => pure ()
    | (n, _) :: rest =>
      if n.utf8ByteSize > 64 then .error (.limits "tuples")
      else if n.startsWith "sys." then .error (.type s!"`{n}` is reserved")
      else if seen.contains n then .error (.type s!"duplicate attribute `{n}`")
      else go (n :: seen) rest
  do
    if attrs.length > 64 then .error (.limits "tuples")
    go [] attrs
    pure { attrs := attrs }

def sortAttrs (attrs : List (String × TypeRef)) : List (String × TypeRef) :=
  let rec ins (x : String × TypeRef) : List (String × TypeRef) → List (String × TypeRef)
    | [] => [x]
    | y :: ys => if compare x.1 y.1 != .gt then x :: y :: ys else y :: ins x ys
  let rec go : List (String × TypeRef) → List (String × TypeRef)
    | [] => []
    | x :: xs => ins x (go xs)
  go attrs

/-- Headings are equal when they carry the same names and types, in any order. -/
def Heading.equiv (a b : Heading) : Bool :=
  sortAttrs a.attrs == sortAttrs b.attrs

inductive Value where
  | bool (b : Bool)
  | int (n : Int)
  | text (s : String)
  | bytes (data : ByteArray)
  | dec (minor : Int) (precision scale : Nat)
  | nominal (name : String) (rep : Value)
  | sum (name : String) (args : List TypeRef) (variant : String)
      (fields : List (String × Value))
  | tuple (slots : List (String × Value))
  | relation (heading : Heading) (tuples : List (List Value))
  deriving BEq

structure Relation where
  heading : Heading
  tuples : List (List Value)
  deriving BEq

def Relation.empty (h : Heading) : Relation where
  heading := h
  tuples := []

def deeRel : Relation :=
  { heading := Heading.empty, tuples := [[]] }

def dumRel : Relation :=
  { heading := Heading.empty, tuples := [] }

mutual
def cmpTypeRef : TypeRef → TypeRef → Ordering
  | .named n xs, .named m ys =>
    match compare n m with
    | .eq => cmpTypeList xs ys
    | o => o
  | .named _ _, _ => .lt
  | _, .named _ _ => .gt
  | .relation xs, .relation ys => cmpAttrList xs ys
  | .relation _, _ => .lt
  | _, .relation _ => .gt
  | .tuple xs, .tuple ys => cmpAttrList xs ys

def cmpTypeList : List TypeRef → List TypeRef → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match cmpTypeRef x y with
    | .eq => cmpTypeList xs ys
    | o => o

def cmpAttrList : List (String × TypeRef) → List (String × TypeRef) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (n, tx) :: xs, (m, ty) :: ys =>
    match compare n m with
    | .eq =>
      match cmpTypeRef tx ty with
      | .eq => cmpAttrList xs ys
      | o => o
    | o => o
end

mutual
def cmpValue : Value → Value → Ordering
  | .bool a, .bool b =>
    if a == b then .eq else if a == false then .lt else .gt
  | .bool _, _ => .lt
  | _, .bool _ => .gt
  | .int a, .int b => compare a b
  | .int _, _ => .lt
  | _, .int _ => .gt
  | .text a, .text b => compare a b
  | .text _, _ => .lt
  | _, .text _ => .gt
  | .bytes a, .bytes b => compare a.data b.data
  | .bytes _, _ => .lt
  | _, .bytes _ => .gt
  | .dec a p s, .dec b q t =>
    if p == q && s == t then compare a b
    else
      match compare p q with
      | .eq => compare s t
      | o => o
  | .dec _ _ _, _ => .lt
  | _, .dec _ _ _ => .gt
  | .nominal n a, .nominal m b =>
    match compare n m with
    | .eq => cmpValue a b
    | o => o
  | .nominal _ _, _ => .lt
  | _, .nominal _ _ => .gt
  | .sum n args v fs, .sum m bargs w gs =>
    match compare n m with
    | .eq =>
      match cmpTypeList args bargs with
      | .eq =>
        match compare v w with
        | .eq => cmpNamed fs gs
        | o => o
      | o => o
    | o => o
  | .sum _ _ _ _, _ => .lt
  | _, .sum _ _ _ _ => .gt
  | .tuple a, .tuple b => cmpNamed a b
  | .tuple _, _ => .lt
  | _, .tuple _ => .gt
  | .relation ha ta, .relation hb tb =>
    match cmpAttrList ha.attrs hb.attrs with
    | .eq => cmpRows ta tb
    | o => o

def cmpNamed : List (String × Value) → List (String × Value) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (_, a) :: as, (_, b) :: bs =>
    match cmpValue a b with
    | .eq => cmpNamed as bs
    | o => o

def cmpSlots : List Value → List Value → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpValue a b with
    | .eq => cmpSlots as bs
    | o => o

def cmpRows : List (List Value) → List (List Value) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpSlots a b with
    | .eq => cmpRows as bs
    | o => o
end

def nameOrder (h : Heading) : List Nat :=
  let rec ins (i : Nat) : List Nat → List Nat
    | [] => [i]
    | j :: js =>
      let ni := (h.attrs[i]?).map (·.1) |>.getD ""
      let nj := (h.attrs[j]?).map (·.1) |>.getD ""
      if compare ni nj != .gt then i :: j :: js else j :: ins i js
  let rec ids (k : Nat) : List (String × TypeRef) → List Nat
    | [] => []
    | _ :: rest => k :: ids (k + 1) rest
  let rec ord : List Nat → List Nat
    | [] => []
    | i :: is => ins i (ord is)
  ord (ids 0 h.attrs)

def permute (tuple : List Value) (ords : List Nat) : List Value :=
  ords.filterMap fun i => tuple[i]?

def logicalTuples (h : Heading) (tuples : List (List Value)) : List (List Value) :=
  let ords := nameOrder h
  let rec ins (x : List Value) : List (List Value) → List (List Value)
    | [] => [x]
    | y :: ys => if cmpSlots x y != .gt then x :: y :: ys else y :: ins x ys
  let rec sort : List (List Value) → List (List Value)
    | [] => []
    | x :: xs => ins x (sort xs)
  sort (tuples.map fun t => permute t ords)

def sortTuples (tuples : List (List Value)) : List (List Value) :=
  let rec ins (x : List Value) : List (List Value) → List (List Value)
    | [] => [x]
    | y :: ys => if cmpSlots x y != .gt then x :: y :: ys else y :: ins x ys
  let rec go : List (List Value) → List (List Value)
    | [] => []
    | x :: xs => ins x (go xs)
  go tuples

def sortBy (ords : List Nat) (rows : List (List Value)) : List (List Value) :=
  let rec cmpTop (left right : List Value) : Ordering :=
    let rec bys : List Nat → Ordering
      | [] => cmpSlots left right
      | i :: is =>
        match left[i]?, right[i]? with
        | some a, some b =>
          match cmpValue a b with
          | .eq => bys is
          | o => o
        | _, _ => cmpSlots left right
    bys ords
  let rec ins (x : List Value) : List (List Value) → List (List Value)
    | [] => [x]
    | y :: ys => if cmpTop x y != .gt then x :: y :: ys else y :: ins x ys
  let rec go : List (List Value) → List (List Value)
    | [] => []
    | x :: xs => ins x (go xs)
  go rows

def natOf (n : Int) : Except RelError Nat :=
  match n.toNat? with
  | some k => pure k
  | none => .error (.type "TOP bounds must satisfy 0 <= n <= m")

mutual
def valueDepth : Value → Nat
  | .nominal _ rep => valueDepth rep + 1
  | .sum _ _ _ fields => namedDepth fields + 1
  | .tuple slots => namedDepth slots + 1
  | .relation _ rows => rowsDepth rows + 1
  | _ => 0

def namedDepth : List (String × Value) → Nat
  | [] => 0
  | (_, v) :: rest => max (valueDepth v) (namedDepth rest)

def rowsDepth : List (List Value) → Nat
  | [] => 0
  | row :: rest => max (listDepth row) (rowsDepth rest)

def listDepth : List Value → Nat
  | [] => 0
  | v :: rest => max (valueDepth v) (listDepth rest)
end

def tooDeep (v : Value) : Bool :=
  decide (valueDepth v > 4)

/-- Build a set. A repeated tuple is stored once. A tuple of the wrong width is a type error. -/
def Relation.tryNew (heading : Heading) (tuples : List (List Value)) : Except RelError Relation := do
  let rec widths : List (List Value) → Except RelError Unit
    | [] => pure ()
    | t :: rest =>
      if t.length != heading.attrs.length then
        .error (.type s!"tuple has {t.length} slots; the heading has {heading.attrs.length}")
      else if t.any tooDeep then
        .error (.limits "depth")
      else
        widths rest
  widths tuples
  pure { heading := heading, tuples := sortTuples tuples.eraseDups }

/-- Relation equality. Attribute order does not matter. -/
def Relation.setEq (a b : Relation) : Bool :=
  a.heading.equiv b.heading && logicalTuples a.heading a.tuples == logicalTuples b.heading b.tuples

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving BEq, Repr

inductive RelCmpOp where
  | eq | ne | subsetEq | subset | supersetEq | superset
  deriving BEq, Repr

inductive BinOp where
  | add | sub | mul | div | concat
  deriving BEq, Repr

inductive ProjectList where
  | only (names : List String)
  | allBut (names : List String)
  deriving BEq, Repr

/-- A `CASE` pattern. `_` binds nothing. A bare name binds the scrutinee. -/
inductive Pattern where
  | wild
  | bind (name : String)
  | variant (ty : String) (args : List TypeRef) (variant : String)
      (fields : List (String × Pattern))
  | tuple (fields : List (String × Pattern))
  deriving Repr

/-- One constructor of a sum. Field order is the declaration order. -/
structure VariantDecl where
  name : String
  fields : List (String × TypeRef)
  deriving Repr

mutual

inductive RelExpr where
  | var (name : String)
  | dee
  | dum
  | current
  | literal (heading : Option Heading) (rows : List (List (String × Scalar)))
  | letIn (name : String) (value body : RelExpr)
  | project (input : RelExpr) (cols : ProjectList)
  | rename (input : RelExpr) (pairs : List (String × String))
  | restrict (input : RelExpr) (pred : BoolExpr)
  | join (left right : RelExpr)
  | times (left right : RelExpr)
  | union (left right : RelExpr)
  | minus (left right : RelExpr)
  | intersect (left right : RelExpr)
  | matching (left right : RelExpr)
  | notMatching (left right : RelExpr)
  | extend (input : RelExpr) (items : List (String × TypeRef × Scalar))
  | summarize (input : RelExpr) (byAttrs : List String) (aggs : List Agg)
  | group (input : RelExpr) (cols : List String) (asName : String)
  | ungroup (input : RelExpr) (attr : String)
  | wrap (input : RelExpr) (cols : List String) (asName : String)
  | unwrap (input : RelExpr) (attr : String)
  | top (input : RelExpr) (from_ to_ : Scalar) (byAttrs : List String) (ord : Option String)

inductive Agg where
  | count (name : String)
  | sum (name : String) (arg : Scalar) (ty : TypeRef)
  | min (name : String) (arg : Scalar) (ty : TypeRef)
  | max (name : String) (arg : Scalar) (ty : TypeRef)
  | and (name : String) (arg : Scalar)
  | or (name : String) (arg : Scalar)

inductive BoolExpr where
  | lit (b : Bool)
  | not (p : BoolExpr)
  | and (p q : BoolExpr)
  | or (p q : BoolExpr)
  | cmp (left : Scalar) (op : CmpOp) (right : Scalar)
  | relCmp (left : RelExpr) (op : RelCmpOp) (right : RelExpr)
  | exists_ (body : RelExpr)
  | startsWith (left right : Scalar)
  | is_ (scrutinee : Scalar) (ty : String) (args : List TypeRef) (variant : String)
  | case_ (scrutinee : Scalar) (arms : List CaseArm)

inductive Scalar where
  | attr (name : String)
  | attrQ (qual name : String)
  | lit (value : Value)
  | param (index : Nat)
  | paramName (name : String)
  | neg (arg : Scalar)
  | bin (op : BinOp) (left right : Scalar)
  | ite (cond : BoolExpr) (then_ else_ : Scalar)
  | selector (ty : String) (arg : Scalar)
  | the (arg : Scalar)
  | cast (arg : Scalar) (ty : TypeRef)
  | construct (ty : String) (args : List TypeRef) (variant : String)
      (fields : List (String × Scalar))
  | case_ (scrutinee : Scalar) (arms : List CaseArm)
  | tupleLit (fields : List (String × Scalar))
  | rel (body : RelExpr)

inductive CaseArm where
  | scalar (pat : Pattern) (guard : Option BoolExpr) (body : Scalar)
  | bool (pat : Pattern) (guard : Option BoolExpr) (body : BoolExpr)

/-- A possrep or a sum. `Option` is built in and is not stored here. -/
inductive TypeDecl where
  | possrep (name : String) (rep : TypeRef) (constraint : Option BoolExpr)
  | union (name : String) (params : List String) (variants : List VariantDecl)
      (constraint : Option BoolExpr)

end

def Agg.name : Agg → String
  | .count n | .sum n _ _ | .min n _ _ | .max n _ _ | .and n _ | .or n _ => n

def Agg.ty : Agg → TypeRef
  | .count _ => intTy
  | .sum _ _ ty | .min _ _ ty | .max _ _ ty => ty
  | .and _ _ | .or _ _ => boolTy

structure RelVar where
  body : Relation
  key : List String
  /-- Every candidate key. The first is `key`, the clustered key. -/
  keys : List (List String) := [key]

/-- What `DROP` names. -/
inductive DropKind where
  | relation
  | view
  | index
  | constraint
  | type
  deriving BEq, Repr

/-- A secondary index. `distinct` is a hash of groups. `sort` is an ordered tree. -/
structure IndexDef where
  name : String
  rel : String
  attrs : List String
  distinct : Bool := false
  sort : Bool := false
  deriving Repr

/-- Base relvars. Every candidate key in `keys` is checked. The first is `key`. -/
structure Db where
  vars : List (String × RelVar)

def Db.empty : Db where
  vars := []

def Db.get (db : Db) (name : String) : Option RelVar :=
  (db.vars.find? fun p => p.1 == name).map (·.2)

def Db.set (db : Db) (name : String) (v : RelVar) : Db :=
  { db with vars := (name, v) :: db.vars.filter fun p => !(p.1 == name) }

structure Ctx where
  db : Db
  params : List Value
  named : List (String × Value) := []
  withs : List (String × Relation)
  image : Option (Heading × List Value)
  types : List TypeDecl := []
  binds : List (String × Value) := []

def Ctx.of (db : Db) : Ctx where
  db := db
  params := []
  withs := []
  image := none

def slot (tuple : List Value) (i : Nat) : Except RelError Value :=
  match tuple[i]? with
  | some v => pure v
  | none => .error (.type "tuple shorter than its heading")

def takeIdx (tuple : List Value) (ords : List Nat) : Except RelError (List Value) :=
  ords.mapM (slot tuple)

structure On where
  left : Nat
  right : Nat

def shared (left right : Heading) : Except RelError (List On) :=
  let rec go (i : Nat) : List (String × TypeRef) → Except RelError (List On)
    | [] => pure []
    | (n, ty) :: rest => do
      let tail ← go (i + 1) rest
      match right.find? n with
      | none => pure tail
      | some (j, ty') =>
        if ty != ty' then .error (.type s!"attribute `{n}` has two types")
        else pure ({ left := i, right := j } :: tail)
  go 0 left.attrs

def agree (on : List On) (left right : List Value) : Except RelError Bool :=
  let rec go : List On → Except RelError Bool
    | [] => pure true
    | p :: rest => do
      let a ← slot left p.left
      let b ← slot right p.right
      if a == b then go rest else pure false
  go on

def alignTuple (src to : Heading) (tuple : List Value) : Except RelError (List Value) := do
  if tuple.length != src.attrs.length then
    .error (.type "tuple shorter than its heading")
  to.attrs.mapM fun (n, ty) => do
    match src.find? n with
    | none => .error (.type s!"missing attribute `{n}`")
    | some (i, ty') =>
      if ty != ty' then .error (.type s!"attribute `{n}` has two types")
      else slot tuple i

def alignAll (src : Relation) (to : Heading) : Except RelError (List (List Value)) := do
  if !(src.heading.equiv to) then
    .error (.type "set operands have different headings")
  src.tuples.mapM (alignTuple src.heading to)

mutual

def valueTy : Value → Except RelError TypeRef
  | .bool _ => pure boolTy
  | .int _ => pure intTy
  | .text _ => pure textTy
  | .bytes _ => pure bytesTy
  | .dec _ p s => pure (decTy p s)
  | .nominal name _ => pure (.named name [])
  | .sum name args _ _ => pure (.named name args)
  | .tuple slots => do
    pure (.tuple (← namedTys slots))
  | .relation h _ => pure (.relation h.attrs)

def namedTys : List (String × Value) → Except RelError (List (String × TypeRef))
  | [] => pure []
  | (name, value) :: rest => do
    pure ((name, ← valueTy value) :: (← namedTys rest))

end

def hasTy (v : Value) (ty : TypeRef) : Except RelError Bool := do
  match v, ty with
  | .bool _, .named "Bool" [] => pure true
  | .int _, .named "Int" [] => pure true
  | .text _, .named "Text" [] => pure true
  | .bytes _, .named "Bytes" [] => pure true
  | .dec _ p s, ty => pure (ty == decTy p s)
  | .nominal name _, .named n [] => pure (name == n)
  | .sum name args _ _, .named n given => pure (name == n && args == given)
  | .relation h _, .relation attrs => pure (Heading.equiv { attrs := h.attrs } { attrs := attrs })
  | .tuple slots, .tuple attrs =>
    pure (slots.length == attrs.length && slots.all fun (n, _) => attrs.any fun a => a.1 == n)
  | _, _ => pure false

def keyOrds (h : Heading) (key : List String) : Except RelError (List Nat) := do
  if key.isEmpty then .error (.type "a key needs an attribute")
  else if key.length > 8 then .error (.limits "tuples")
  else
    key.mapM fun name =>
      match h.find? name with
      | some (i, _) => pure i
      | none => .error (.type s!"missing attribute `{name}`")

def keysEqual (ords : List Nat) (a b : List Value) : Except RelError Bool := do
  let ka ← takeIdx a ords
  let kb ← takeIdx b ords
  pure (ka == kb)

def checkKeys (ords : List Nat) : List (List Value) → Except RelError Unit
  | [] => pure ()
  | t :: ts => do
    let rec clash : List (List Value) → Except RelError Unit
      | [] => pure ()
      | a :: as => do
        if ← keysEqual ords a t then .error (.constraint "duplicate key")
        else clash as
    clash ts
    checkKeys ords ts

/-- `INSERT`. A key that is already present is an error, including a repeated tuple. -/
def addInsert (ords : List Nat) (acc : List (List Value)) : List (List Value) → Except RelError (List (List Value))
  | [] => pure acc
  | t :: ts => do
    let rec clash : List (List Value) → Except RelError Bool
      | [] => pure false
      | a :: as => do
        if ← keysEqual ords a t then pure true else clash as
    if ← clash acc then .error (.constraint "duplicate key")
    else addInsert ords (acc ++ [t]) ts

/-- `R UNION expr` as an assignment. An equal tuple stays. The same key with a different tuple is an error. -/
def addUnion (ords : List Nat) (acc : List (List Value)) : List (List Value) → Except RelError (List (List Value))
  | [] => pure acc
  | t :: ts => do
    let rec find : List (List Value) → Except RelError (Option (List Value))
      | [] => pure none
      | a :: as => do
        if ← keysEqual ords a t then pure (some a) else find as
    match ← find acc with
    | none => addUnion ords (acc ++ [t]) ts
    | some a =>
      if a == t then addUnion ords acc ts
      else .error (.constraint "duplicate key")

/-- `R MINUS expr` deletes a stored tuple only when the whole tuple is equal. -/
def dropEqual (acc extra : List (List Value)) : List (List Value) :=
  acc.filter fun a => !(extra.any fun b => b == a)

def setAt (xs : List Value) (i : Nat) (v : Value) : List Value :=
  let rec go (k : Nat) : List Value → List Value
    | [] => []
    | x :: rest => if k == i then v :: rest else x :: go (k + 1) rest
  go 0 xs

def lookup (ctx : Ctx) (name : String) : Except RelError Relation :=
  match ctx.withs.find? fun p => p.1 == name with
  | some (_, r) => pure r
  | none =>
    match ctx.db.get name with
    | some v => pure v.body
    | none => .error (.type s!"relation `{name}`")

def indices (h : Heading) (names : List String) : Except RelError (List Nat) :=
  names.mapM fun name =>
    match h.find? name with
    | some (i, _) => pure i
    | none => .error (.type s!"missing attribute `{name}`")

def exceptIdx (h : Heading) (drop : List Nat) : List Nat :=
  let rec go (i : Nat) : List (String × TypeRef) → List Nat
    | [] => []
    | _ :: rest =>
      if drop.contains i then go (i + 1) rest else i :: go (i + 1) rest
  go 0 h.attrs

def headingAt (h : Heading) (ords : List Nat) : Except RelError Heading := do
  let attrs ← ords.mapM fun i =>
    match h.attrs[i]? with
    | some a => pure a
    | none => .error (.type "missing attribute")
  headingOf attrs

def applyCmp (op : CmpOp) (o : Ordering) : Bool :=
  match op, o with
  | .eq, .eq => true
  | .ne, .eq => false
  | .ne, _ => true
  | .lt, .lt => true
  | .le, .gt => false
  | .le, _ => true
  | .gt, .gt => true
  | .ge, .lt => false
  | .ge, _ => true
  | .eq, _ => false
  | .lt, _ => false
  | .gt, _ => false

def i64Min : Int := -9223372036854775808

def i64Max : Int := 9223372036854775807

def fitI64 (n : Int) : Except RelError Value :=
  if decide (n < i64Min || i64Max < n) then .error (.arithmetic "overflow")
  else pure (.int n)

/-- Quotient truncated toward zero. Lean's `Int` division floors. -/
def tdiv (x y : Int) : Int :=
  if y == 0 then 0
  else
    let q := x / y
    if (x < 0) != (y < 0) && x % y != 0 then q + 1 else q

def pow10 : Nat → Nat
  | 0 => 1
  | n + 1 => pow10 n * 10

def decFits (minor : Int) (precision scale : Nat) : Bool :=
  decide (1 ≤ precision && precision ≤ 38 && scale ≤ precision) &&
    decide (minor.natAbs < pow10 precision)

def fitDec (minor : Int) (precision scale : Nat) : Except RelError Value :=
  if decFits minor precision scale then pure (.dec minor precision scale)
  else .error (.arithmetic "overflow")

def typeName : TypeRef → Option String
  | .named name _ => some name
  | _ => none

def findType (types : List TypeDecl) (name : String) : Option TypeDecl :=
  types.find? fun d =>
    match d with
    | .possrep n _ _ => n == name
    | .union n _ _ _ => n == name

def variantOf (types : List TypeDecl) (ty : String) (args : List TypeRef) (variant : String) :
    Except RelError (List (String × TypeRef)) := do
  if ty == "Option" then
    match args with
    | [arg] =>
      match variant with
      | "None" => pure []
      | "Some" => pure [("value", arg)]
      | _ => .error (.type s!"unknown variant `Option::{variant}`")
    | _ => .error (.type "Option needs one type argument")
  else
    match findType types ty with
    | some (.union _ params variants _) =>
      if params.length != args.length then
        .error (.type s!"`{ty}` expects {params.length} type arguments")
      else
        match variants.find? fun v => v.name == variant with
        | some v => pure v.fields
        | none => .error (.type s!"unknown variant `{ty}::{variant}`")
    | some (.possrep ..) => .error (.type s!"`{ty}` is a possrep")
    | none => .error (.type s!"unknown type `{ty}`")

def bindPat (types : List TypeDecl) (pat : Pattern) (v : Value) :
    Except RelError (Option (List (String × Value))) := do
  match pat, v with
  | .wild, _ => pure (some [])
  | .bind name, _ => pure (some [(name, v)])
  | .variant ty args variant fields, .sum n given w slots =>
    if ty != n || variant != w || !(args.isEmpty || args == given) then
      pure none
    else
      let decl ← variantOf types ty (if args.isEmpty then given else args) variant
      let rec go : List (String × Pattern) → Except RelError (Option (List (String × Value)))
        | [] => pure (some [])
        | (field, nested) :: rest =>
          if (decl.find? fun p => p.1 == field).isNone then
            .error (.type s!"unknown field `{field}`")
          else
            match slots.find? fun p => p.1 == field with
            | none => pure none
            | some (_, fv) => do
              match ← bindPat types nested fv with
              | none => pure none
              | some here =>
                match ← go rest with
                | none => pure none
                | some more => pure (some (here ++ more))
      go fields
  | .variant _ _ _ _, _ => pure none
  | .tuple fields, .tuple slots =>
    let rec goTuple : List (String × Pattern) → Except RelError (Option (List (String × Value)))
      | [] => pure (some [])
      | (field, nested) :: rest =>
        match slots.find? fun p => p.1 == field with
        | none => .error (.type s!"unknown field `{field}`")
        | some (_, fv) => do
          match ← bindPat types nested fv with
          | none => pure none
          | some here =>
            match ← goTuple rest with
            | none => pure none
            | some more => pure (some (here ++ more))
    goTuple fields
  | .tuple _, _ => pure none

def bytePrefix (pre data : ByteArray) : Bool :=
  decide (pre.size ≤ data.size) &&
    (List.range pre.size).all fun i => pre.get! i == data.get! i

def keySets (v : RelVar) : List (List String) :=
  if v.keys.isEmpty then [v.key] else v.keys

def guardKeys (v : RelVar) (rows : List (List Value)) : Except RelError Unit :=
  keySets v |>.foldlM (fun (_ : Unit) k => do
    let ords ← keyOrds v.body.heading k
    checkKeys ords rows) ()

def bucket (ords : List Nat) (rows : List (List Value)) :
    Except RelError (List (List Value × List (List Value))) :=
  let rec put (key : List Value) (row : List Value) :
      List (List Value × List (List Value)) → List (List Value × List (List Value))
    | [] => [(key, [row])]
    | (k, rs) :: rest =>
      if k == key then (k, rs ++ [row]) :: rest else (k, rs) :: put key row rest
  rows.foldlM (fun acc row => do
    let key ← takeIdx row ords
    pure (put key row acc)) []

mutual

def evalRowAt (room : Nat) (checking : List String) (ctx : Ctx) :
    List (String × Scalar) → Except RelError (List (String × Value))
  | [] => pure []
  | (n, s) :: rest => do
    let tail ← evalRowAt room checking ctx rest
    let v ← evalScalarAt room checking ctx s
    pure ((n, v) :: tail)
termination_by row => (room, sizeOf row, 0)

def evalLitAt (room : Nat) (checking : List String) (ctx : Ctx) :
    List (List (String × Scalar)) → Except RelError (List (List (String × Value)))
  | [] => pure []
  | row :: rest => do
    let tail ← evalLitAt room checking ctx rest
    pure ((← evalRowAt room checking ctx row) :: tail)
termination_by rows => (room, sizeOf rows, 0)

def evalExtendAt (room : Nat) (checking : List String) (ctx : Ctx) :
    List (String × TypeRef × Scalar) → Except RelError (List Value)
  | [] => pure []
  | (_, ty, s) :: rest => do
    let tail ← evalExtendAt room checking ctx rest
    let v ← evalScalarAt room checking ctx s
    if !(← hasTy v ty) then
      .error (.type "extend type")
    else
      pure (v :: tail)
termination_by items => (room, sizeOf items, 0)

def evalAggValsAt (room : Nat) (checking : List String) (ctx : Ctx) (heading : Heading)
    (members : List (List Value)) : List Agg → Except RelError (List Value)
  | [] => pure []
  | a :: rest => do
    let tail ← evalAggValsAt room checking ctx heading members rest
    let v ← evalAggAt room checking ctx heading a members
    if !(← hasTy v a.ty) then
      .error (.type "aggregate type")
    else
      pure (v :: tail)
termination_by aggs => (room, sizeOf aggs, 0)

def evalTupleAt (room : Nat) (checking : List String) (ctx : Ctx) :
    List (String × Scalar) → Except RelError (List (String × Value))
  | [] => pure []
  | (n, s) :: rest => do
    let v ← evalScalarAt room checking ctx s
    pure ((n, v) :: (← evalTupleAt room checking ctx rest))
termination_by xs => (room, sizeOf xs, 0)

def evalDeclAt (room : Nat) (checking : List String) (ctx : Ctx)
    (fields : List (String × Scalar)) :
    List (String × TypeRef) → Except RelError (List (String × Value))
  | [] => pure []
  | (n, fty) :: rest => do
    match h : fields.find? fun p => p.1 == n with
    | none => .error (.type s!"missing field `{n}`")
    | some (_, s) => do
      have : sizeOf s < sizeOf fields := by
        have hmem := List.mem_of_find?_eq_some h
        exact Nat.lt_trans (by simp +arith) (List.sizeOf_lt_of_mem hmem)
      let built ← evalScalarAt room checking ctx s
      if !(← hasTy built fty) then
        .error (.type s!"field `{n}`")
      else
        pure ((n, built) :: (← evalDeclAt room checking ctx fields rest))
termination_by decl => (room, sizeOf fields, sizeOf decl)

def evalRelAt (room : Nat) (checking : List String) (ctx : Ctx) (e : RelExpr) : Except RelError Relation :=
  match e with
  | .dee => pure deeRel
  | .dum => pure dumRel
  | .current =>
    match ctx.image with
    | none => .error (.type "TUPLE needs a current tuple")
    | some (h, t) => Relation.tryNew h [t]
  | .var name => lookup ctx name
  | .letIn name value body => do
    let bound ← evalRelAt room checking ctx value
    evalRelAt room checking { ctx with withs := (name, bound) :: ctx.withs } body
  | .literal heading rows => do
    let lit ← evalLitAt room checking ctx rows
    let heading ← match heading with
      | some h => pure h
      | none =>
        match lit with
        | [] => .error (.type "relation literal needs a heading")
        | row :: _ => do
          let attrs ← row.mapM fun (n, v) => do
            let ty ← valueTy v
            pure (n, ty)
          headingOf attrs
    let rec pack (row : List (String × Value)) : Except RelError (List Value) :=
      heading.attrs.mapM fun (n, _) =>
        match row.find? fun p => p.1 == n with
        | some (_, v) => pure v
        | none => .error (.type s!"missing attribute `{n}`")
    let rec packAll : List (List (String × Value)) → Except RelError (List (List Value))
      | [] => pure []
      | r :: rs => do
        let one ← pack r
        let more ← packAll rs
        pure (one :: more)
    Relation.tryNew heading (← packAll lit)
  | .project input cols => do
    let rel ← evalRelAt room checking ctx input
    let ords ← match cols with
      | .only names => indices rel.heading names
      | .allBut names => do
        let drop ← indices rel.heading names
        pure (exceptIdx rel.heading drop)
    let heading ← headingAt rel.heading ords
    let rec projRows : List (List Value) → Except RelError (List (List Value))
      | [] => pure []
      | t :: ts => do
        let one ← takeIdx t ords
        let rest ← projRows ts
        pure (one :: rest)
    Relation.tryNew heading (← projRows rel.tuples)
  | .rename input pairs => do
    let rel ← evalRelAt room checking ctx input
    let rec sources : List (String × String) → Except RelError Unit
      | [] => pure ()
      | (from_, _) :: rest => do
        if rel.heading.find? from_ |>.isNone then
          .error (.type s!"missing attribute `{from_}`")
        else
          sources rest
    sources pairs
    let rec renamed : List (String × TypeRef) → List (String × TypeRef)
      | [] => []
      | (n, ty) :: rest =>
        let n' := (pairs.find? fun p => p.1 == n).map (·.2) |>.getD n
        (n', ty) :: renamed rest
    let heading ← headingOf (renamed rel.heading.attrs)
    Relation.tryNew heading rel.tuples
  | .restrict input pred => do
    let rel ← evalRelAt room checking ctx input
    let kept ← rel.tuples.foldrM (fun t acc => do
      let keep ← evalBoolAt room checking { ctx with image := some (rel.heading, t) } pred
      pure (if keep then t :: acc else acc)) []
    Relation.tryNew rel.heading kept
  | .join left right => do
    let a ← evalRelAt room checking ctx left
    let b ← evalRelAt room checking ctx right
    let on ← shared a.heading b.heading
    let rightOrds := exceptIdx b.heading (on.map (·.right))
    let extra ← headingAt b.heading rightOrds
    let heading ← headingOf (a.heading.attrs ++ extra.attrs)
    let rec joinRows : List (List Value) → Except RelError (List (List Value))
      | [] => pure []
      | t :: ts => do
        let rec joinNest : List (List Value) → Except RelError (List (List Value))
          | [] => pure []
          | u :: us => do
            let ok ← agree on t u
            let rest ← joinNest us
            if ok then
              let more ← takeIdx u rightOrds
              pure ((t ++ more) :: rest)
            else
              pure rest
        pure ((← joinNest b.tuples) ++ (← joinRows ts))
    Relation.tryNew heading (← joinRows a.tuples)
  | .times left right => do
    let a ← evalRelAt room checking ctx left
    let b ← evalRelAt room checking ctx right
    let on ← shared a.heading b.heading
    if !on.isEmpty then
      .error (.type "TIMES has a shared attribute")
    else
      let heading ← headingOf (a.heading.attrs ++ b.heading.attrs)
      let rec timeRows : List (List Value) → Except RelError (List (List Value))
        | [] => pure []
        | t :: ts => do
          let rec timeNest : List (List Value) → List (List Value)
            | [] => []
            | u :: us => (t ++ u) :: timeNest us
          pure (timeNest b.tuples ++ (← timeRows ts))
      Relation.tryNew heading (← timeRows a.tuples)
  | .union left right => do
    let a ← evalRelAt room checking ctx left
    let b ← evalRelAt room checking ctx right
    Relation.tryNew a.heading (a.tuples ++ (← alignAll b a.heading))
  | .minus left right => do
    let a ← evalRelAt room checking ctx left
    let b ← evalRelAt room checking ctx right
    let gone ← alignAll b a.heading
    Relation.tryNew a.heading (dropEqual a.tuples gone)
  | .intersect left right => do
    let a ← evalRelAt room checking ctx left
    let b ← evalRelAt room checking ctx right
    let keep ← alignAll b a.heading
    Relation.tryNew a.heading (a.tuples.filter fun t => keep.any fun u => u == t)
  | .matching left right => do
    let a ← evalRelAt room checking ctx left
    let b ← evalRelAt room checking ctx right
    let on ← shared a.heading b.heading
    let rec semiRows : List (List Value) → Except RelError (List (List Value))
      | [] => pure []
      | t :: ts => do
        let rec semiHit : List (List Value) → Except RelError Bool
          | [] => pure false
          | u :: us => do
            if ← agree on t u then pure true else semiHit us
        let rest ← semiRows ts
        if ← semiHit b.tuples then pure (t :: rest) else pure rest
    Relation.tryNew a.heading (← semiRows a.tuples)
  | .notMatching left right => do
    let a ← evalRelAt room checking ctx left
    let b ← evalRelAt room checking ctx right
    let on ← shared a.heading b.heading
    let rec antiRows : List (List Value) → Except RelError (List (List Value))
      | [] => pure []
      | t :: ts => do
        let rec antiHit : List (List Value) → Except RelError Bool
          | [] => pure false
          | u :: us => do
            if ← agree on t u then pure true else antiHit us
        let rest ← antiRows ts
        if ← antiHit b.tuples then pure rest else pure (t :: rest)
    Relation.tryNew a.heading (← antiRows a.tuples)
  | .extend input items => do
    let rel ← evalRelAt room checking ctx input
    let heading ← headingOf (rel.heading.attrs ++ items.map fun (n, ty, _) => (n, ty))
    if rel.tuples.isEmpty then
      Relation.tryNew heading []
    else
      let built ← rel.tuples.foldrM (fun t acc => do
        let here := { ctx with image := some (rel.heading, t) }
        pure ((t ++ (← evalExtendAt room checking here items)) :: acc)) []
      Relation.tryNew heading built
  | .summarize input byAttrs aggs => do
    let rel ← evalRelAt room checking ctx input
    let ords ← indices rel.heading byAttrs
    let groupHeading ← headingAt rel.heading ords
    let heading ← headingOf (groupHeading.attrs ++ aggs.map fun a => (a.name, a.ty))
    let one (members : List (List Value)) : Except RelError (List Value) := do
      let key ← match members with
        | [] => pure []
        | t :: _ => takeIdx t ords
      let vals ← evalAggValsAt room checking ctx rel.heading members aggs
      pure (key ++ vals)
    if byAttrs.isEmpty then
      Relation.tryNew heading [← one rel.tuples]
    else if rel.tuples.isEmpty then
      Relation.tryNew heading []
    else do
      let groups ← bucket ords rel.tuples
      let built ← groups.foldrM (fun (_, members) acc => do
        pure ((← one members) :: acc)) []
      Relation.tryNew heading built
  | .group input cols asName => do
    let rel ← evalRelAt room checking ctx input
    let packed ← indices rel.heading cols
    let keep := exceptIdx rel.heading packed
    let nestedHeading ← headingAt rel.heading packed
    let keepHeading ← headingAt rel.heading keep
    let heading ← headingOf (keepHeading.attrs ++ [(asName, .relation nestedHeading.attrs)])
    if rel.tuples.isEmpty then
      if keep.isEmpty then
        let nested ← Relation.tryNew nestedHeading []
        Relation.tryNew heading [[.relation nested.heading nested.tuples]]
      else
        Relation.tryNew heading []
    else do
      let groups ← bucket keep rel.tuples
      let rec grpEach : List (List Value × List (List Value)) → Except RelError (List (List Value))
        | [] => pure []
        | (key, members) :: rest => do
          let rec grpNest : List (List Value) → Except RelError (List (List Value))
            | [] => pure []
            | t :: ts => do
              pure ((← takeIdx t packed) :: (← grpNest ts))
          let nested ← Relation.tryNew nestedHeading (← grpNest members)
          pure ((key ++ [.relation nested.heading nested.tuples]) :: (← grpEach rest))
      Relation.tryNew heading (← grpEach groups)
  | .ungroup input attr => do
    let rel ← evalRelAt room checking ctx input
    match rel.heading.find? attr with
    | none => .error (.type s!"missing attribute `{attr}`")
    | some (i, ty) =>
      match ty with
      | .relation attrs => do
        let nested ← headingOf attrs
        let heading ← headingOf ((rel.heading.attrs.take i) ++ attrs ++ (rel.heading.attrs.drop (i + 1)))
        let rec unRows : List (List Value) → Except RelError (List (List Value))
          | [] => pure []
          | t :: ts => do
            match ← slot t i with
            | .relation h inner => do
              if !(h.equiv nested) then
                .error (.type s!"`{attr}` relation heading does not match its type")
              else
                let rec unSplice : List (List Value) → Except RelError (List (List Value))
                  | [] => pure []
                  | u :: us => do
                    let aligned ← alignTuple h nested u
                    pure ((t.take i ++ aligned ++ t.drop (i + 1)) :: (← unSplice us))
                pure ((← unSplice inner) ++ (← unRows ts))
            | _ => .error (.type s!"`{attr}` is not a relation value")
        Relation.tryNew heading (← unRows rel.tuples)
      | _ => .error (.type s!"`{attr}` is not a relation value")
  | .wrap input cols asName => do
    let rel ← evalRelAt room checking ctx input
    let packed ← indices rel.heading cols
    let keep := exceptIdx rel.heading packed
    let nested ← headingAt rel.heading packed
    let keepHeading ← headingAt rel.heading keep
    let heading ← headingOf (keepHeading.attrs ++ [(asName, .tuple nested.attrs)])
    let rec wrapRows : List (List Value) → Except RelError (List (List Value))
      | [] => pure []
      | t :: ts => do
        let inner ← takeIdx t packed
        let outer ← takeIdx t keep
        let named := (nested.attrs.map (·.1)).zip inner
        pure ((outer ++ [.tuple named]) :: (← wrapRows ts))
    Relation.tryNew heading (← wrapRows rel.tuples)
  | .unwrap input attr => do
    let rel ← evalRelAt room checking ctx input
    match rel.heading.find? attr with
    | none => .error (.type s!"missing attribute `{attr}`")
    | some (i, ty) =>
      match ty with
      | .tuple attrs => do
        let heading ← headingOf ((rel.heading.attrs.take i) ++ attrs ++ (rel.heading.attrs.drop (i + 1)))
        let rec unwrapRows : List (List Value) → Except RelError (List (List Value))
          | [] => pure []
          | t :: ts => do
            match ← slot t i with
            | .tuple inner =>
              let vals := inner.map (·.2)
              if vals.length != attrs.length then
                .error (.type s!"`{attr}` tuple width does not match its type")
              else
                pure ((t.take i ++ vals ++ t.drop (i + 1)) :: (← unwrapRows ts))
            | _ => .error (.type s!"`{attr}` is not a tuple value")
        Relation.tryNew heading (← unwrapRows rel.tuples)
      | _ => .error (.type s!"`{attr}` is not a tuple value")
  | .top input from_ to_ byAttrs ord => do
    let rel ← evalRelAt room checking ctx input
    let start ← match ← evalScalarAt room checking ctx from_ with
      | .int n => natOf n
      | _ => .error (.type "TOP bound must be an integer")
    let stop ← match ← evalScalarAt room checking ctx to_ with
      | .int n => natOf n
      | _ => .error (.type "TOP bound must be an integer")
    if start > stop then
      .error (.type "TOP bounds must satisfy 0 <= n <= m")
    else
      let ords ← indices rel.heading byAttrs
      let ordered := sortBy ords rel.tuples
      let last := min stop ordered.length
      if start >= ordered.length || start >= stop then
        match ord with
        | none => Relation.tryNew rel.heading []
        | some name => do
          let heading ← headingOf (rel.heading.attrs ++ [(name, intTy)])
          Relation.tryNew heading []
      else do
        let slice := (ordered.drop start).take (last - start)
        match ord with
        | none => Relation.tryNew rel.heading slice
        | some name => do
          let heading ← headingOf (rel.heading.attrs ++ [(name, intTy)])
          let rec tag (k : Nat) : List (List Value) → List (List Value)
            | [] => []
            | t :: ts => (t ++ [.int (Int.ofNat (start + k + 1))]) :: tag (k + 1) ts
          Relation.tryNew heading (tag 0 slice)

termination_by (room, sizeOf e, 0)

def evalBoolAt (room : Nat) (checking : List String) (ctx : Ctx) (e : BoolExpr) : Except RelError Bool :=
  match e with
  | .lit b => pure b
  | .not p => do
    pure (!(← evalBoolAt room checking ctx p))
  | .and p q =>
    match evalBoolAt room checking ctx p with
    | .error e => .error e
    | .ok false => .ok false
    | .ok true => evalBoolAt room checking ctx q
  | .or p q =>
    match evalBoolAt room checking ctx p with
    | .error e => .error e
    | .ok true => .ok true
    | .ok false => evalBoolAt room checking ctx q
  | .cmp left op right => do
    let a ← evalScalarAt room checking ctx left
    let b ← evalScalarAt room checking ctx right
    pure (applyCmp op (cmpValue a b))
  | .relCmp left op right => do
    let a ← evalRelAt room checking ctx left
    let b ← evalRelAt room checking ctx right
    if !(a.heading.equiv b.heading) then
      .error (.type "relation comparison headings differ")
    else
      let lb := logicalTuples a.heading a.tuples
      let rb := logicalTuples b.heading b.tuples
      let sub := lb.all fun t => rb.contains t
      let sup := rb.all fun t => lb.contains t
      let eq := sub && sup
      match op with
      | .eq => pure eq
      | .ne => pure (!eq)
      | .subsetEq => pure sub
      | .subset => pure (sub && !eq)
      | .supersetEq => pure sup
      | .superset => pure (sup && !eq)
  | .exists_ body => do
    let rel ← evalRelAt room checking ctx body
    pure (!rel.tuples.isEmpty)
  | .startsWith left right => do
    match ← evalScalarAt room checking ctx left, ← evalScalarAt room checking ctx right with
    | .text a, .text b => pure (a.startsWith b)
    | .bytes a, .bytes b => pure (bytePrefix b a)
    | _, _ => .error (.type "STARTS_WITH")
  | .is_ scrutinee ty args variant => do
    match ← evalScalarAt room checking ctx scrutinee with
    | .sum n given w _ =>
      pure (n == ty && w == variant && (args.isEmpty || args == given))
    | _ => pure false
  | .case_ scrutinee arms => do
    let v ← evalScalarAt room checking ctx scrutinee
    let rec go (arms : List CaseArm) : Except RelError Bool :=
      match arms with
      | [] => .error (.type "non-exhaustive CASE")
      | .scalar _ _ _ :: _ => .error (.type "CASE mixes scalar and boolean arms")
      | .bool pat guard body :: rest => do
        match ← armCtxAt room checking ctx v pat guard with
        | some here => evalBoolAt room checking here body
        | none => go rest
    termination_by (room, sizeOf arms, 0)
    go arms

termination_by (room, sizeOf e, 0)

def armCtxAt (room : Nat) (checking : List String) (ctx : Ctx) (v : Value) (pat : Pattern) (guard : Option BoolExpr) :
    Except RelError (Option Ctx) := do
  match ← bindPat ctx.types pat v with
  | none => pure none
  | some binds =>
    let here := { ctx with binds := binds ++ ctx.binds }
    match guard with
    | none => pure (some here)
    | some g =>
      if ← evalBoolAt room checking here g then pure (some here) else pure none

termination_by (room, sizeOf guard, 0)

def applySelectorAt (room : Nat) (checking : List String) (ctx : Ctx) (ty : String) (arg : Value) : Except RelError Value := do
  match findType ctx.types ty with
  | none => .error (.type s!"unknown type `{ty}`")
  | some (.union ..) => .error (.type s!"`{ty}` is a sum")
  | some (.possrep _ rep constraint) => do
    if !(← hasTy arg rep) then
      .error (.type s!"selector `{ty}`")
    else
      match constraint with
      | none =>
        let value := Value.nominal ty arg
        if tooDeep value then .error (.limits "depth") else pure value
      | some pred =>
        if checking.contains ty then
          .error (.type "recursive type")
        else
          match room with
          | 0 => .error (.type "recursive type")
          | room + 1 => do
            let here := { ctx with binds := ("value", arg) :: ctx.binds }
            if ← evalBoolAt room (ty :: checking) here pred then
              let value := Value.nominal ty arg
              if tooDeep value then .error (.limits "depth") else pure value
            else .error (.constraint s!"type `{ty}`")

termination_by (room, 0, 0)

def evalScalarAt (room : Nat) (checking : List String) (ctx : Ctx) (e : Scalar) : Except RelError Value :=
  match e with
  | .lit v => pure v
  | .param index =>
    match ctx.params[index]? with
    | some v => pure v
    | none => .error (.type s!"parameter ${index + 1} is not bound")
  | .paramName name =>
    match ctx.named.find? fun p => p.1 == name with
    | some (_, v) => pure v
    | none => .error (.type s!"parameter `:{name}` is not bound")
  | .attrQ _ _ => .error (.unsupported "qualified attribute is not implemented")
  | .attr name =>
    match ctx.binds.find? fun p => p.1 == name with
    | some (_, v) => pure v
    | none =>
      match ctx.image with
      | none => .error (.type "attribute needs a current tuple")
      | some (h, t) =>
        match h.find? name with
        | none => .error (.type s!"missing attribute `{name}`")
        | some (i, _) => slot t i
  | .neg arg => do
    match ← evalScalarAt room checking ctx arg with
    | .int n => fitI64 (-n)
    | .dec minor p s => fitDec (-minor) p s
    | _ => .error (.type "unary minus")
  | .bin op left right => do
    let a ← evalScalarAt room checking ctx left
    let b ← evalScalarAt room checking ctx right
    match op, a, b with
    | .add, .int x, .int y => fitI64 (x + y)
    | .sub, .int x, .int y => fitI64 (x - y)
    | .mul, .int x, .int y => fitI64 (x * y)
    | .div, .int _, .int 0 => .error (.arithmetic "division by zero")
    | .div, .int x, .int y => fitI64 (tdiv x y)
    | .add, .dec x p s, .dec y q t =>
      if p == q && s == t then fitDec (x + y) p s else .error (.type "scalar operands")
    | .sub, .dec x p s, .dec y q t =>
      if p == q && s == t then fitDec (x - y) p s else .error (.type "scalar operands")
    | .mul, .dec x p s, .dec y q t =>
      if p == q && s == t then fitDec (x * y) p s else .error (.type "scalar operands")
    | .div, .dec x p s, .dec y q t =>
      if p == q && s == t then
        if y == 0 then .error (.arithmetic "division by zero")
        else if x % y != 0 then .error (.arithmetic "inexact decimal division")
        else fitDec (tdiv x y) p s
      else
        .error (.type "scalar operands")
    | .concat, .text x, .text y =>
      let out := x ++ y
      if out.utf8ByteSize > 1048576 then .error (.tupleTooLarge out.utf8ByteSize)
      else pure (.text out)
    | _, _, _ => .error (.type "scalar operands")
  | .ite cond then_ else_ =>
    match evalBoolAt room checking ctx cond with
    | .error e => .error e
    | .ok true => evalScalarAt room checking ctx then_
    | .ok false => evalScalarAt room checking ctx else_
  | .selector ty arg => do
    applySelectorAt room checking ctx ty (← evalScalarAt room checking ctx arg)
  | .the arg => do
    match ← evalScalarAt room checking ctx arg with
    | .nominal _ rep => pure rep
    | _ => .error (.type "THE")
  | .cast arg ty => do
    let v ← evalScalarAt room checking ctx arg
    if ← hasTy v ty then
      pure v
    else
      match v, ty with
      | .int n, _ =>
        if ty == intTy then pure v
        else if ty == decTy 18 0 then fitDec n 18 0
        else
          match typeName ty with
          | some name =>
            match findType ctx.types name with
            | some (.possrep pname _ _) => applySelectorAt room checking ctx pname v
            | _ => .error (.type "CAST")
          | none => .error (.type "CAST")
      | .dec minor _ 0, _ =>
        if ty == intTy then fitI64 minor
        else .error (.type "CAST")
      | _, _ => .error (.type "CAST")
  | .construct ty args variant fields => do
    let decl ← variantOf ctx.types ty args variant
    if fields.length != decl.length then
      .error (.type "constructor fields")
    else if (fields.map (·.1)).eraseDups.length != fields.length then
      .error (.type "duplicate field")
    else
      let slots ← evalDeclAt room checking ctx fields decl
      let value : Value := .sum ty args variant slots
      match findType ctx.types ty with
      | some (.union _ params _ constraint) =>
        if params.isEmpty then
          match constraint with
          | none => pure value
          | some pred =>
            if checking.contains ty then
              .error (.type "recursive type")
            else
              match room with
              | 0 => .error (.type "recursive type")
              | room + 1 => do
                let here := { ctx with binds := ("value", value) :: ctx.binds }
                if ← evalBoolAt room (ty :: checking) here pred then
                  if tooDeep value then .error (.limits "depth") else pure value
                else .error (.constraint s!"type `{ty}`")
        else if constraint.isSome then
          .error (.type "a template cannot carry a constraint")
        else if tooDeep value then .error (.limits "depth") else pure value
      | _ =>
        if tooDeep value then .error (.limits "depth") else pure value
  | .case_ scrutinee arms => do
    let v ← evalScalarAt room checking ctx scrutinee
    let rec go (arms : List CaseArm) : Except RelError Value :=
      match arms with
      | [] => .error (.type "non-exhaustive CASE")
      | .bool _ _ _ :: _ => .error (.type "CASE mixes scalar and boolean arms")
      | .scalar pat guard body :: rest => do
        match ← armCtxAt room checking ctx v pat guard with
        | some here => evalScalarAt room checking here body
        | none => go rest
    termination_by (room, sizeOf arms, 0)
    go arms
  | .tupleLit fields => do
    if (fields.map (·.1)).eraseDups.length != fields.length then
      .error (.type "duplicate field")
    else
      let slots ← evalTupleAt room checking ctx fields
      let value := Value.tuple slots
      if tooDeep value then .error (.limits "depth") else pure value
  | .rel body => do
    let rel ← evalRelAt room checking ctx body
    let value := Value.relation rel.heading rel.tuples
    if tooDeep value then .error (.limits "depth") else pure value

termination_by (room, sizeOf e, 0)

def evalAggAt (room : Nat) (checking : List String) (ctx : Ctx) (heading : Heading) (agg : Agg)
    (members : List (List Value)) : Except RelError Value :=
  match agg with
    | .count _ => pure (.int (Int.ofNat members.length))
    | .sum _ arg _ =>
      match members with
      | [] => .error (.arithmetic "empty aggregate")
      | t :: ts => do
        match ← evalScalarAt room checking { ctx with image := some (heading, t) } arg with
        | .int n => do
          let total ← ts.foldlM (fun acc u => do
            match ← evalScalarAt room checking { ctx with image := some (heading, u) } arg with
            | .int m => pure (acc + m)
            | _ => .error (.type "SUM")) n
          fitI64 total
        | .dec minor p s => do
          let total ← ts.foldlM (fun acc u => do
            match ← evalScalarAt room checking { ctx with image := some (heading, u) } arg with
            | .dec m q t =>
              if p == q && s == t then pure (acc + m) else .error (.type "SUM")
            | _ => .error (.type "SUM")) minor
          fitDec total p s
        | _ => .error (.type "SUM")
    | .min _ arg _ => extremeAt room checking ctx heading arg members true
    | .max _ arg _ => extremeAt room checking ctx heading arg members false
    | .and _ arg =>
      match members with
      | [] => .error (.arithmetic "empty aggregate")
      | t :: ts => do
        match ← evalScalarAt room checking { ctx with image := some (heading, t) } arg with
        | .bool bit => do
          let total ← ts.foldlM (fun acc u => do
            match ← evalScalarAt room checking { ctx with image := some (heading, u) } arg with
            | .bool next => pure (acc && next)
            | _ => .error (.type "AND")) bit
          pure (.bool total)
        | _ => .error (.type "AND")
    | .or _ arg =>
      match members with
      | [] => .error (.arithmetic "empty aggregate")
      | t :: ts => do
        match ← evalScalarAt room checking { ctx with image := some (heading, t) } arg with
        | .bool bit => do
          let total ← ts.foldlM (fun acc u => do
            match ← evalScalarAt room checking { ctx with image := some (heading, u) } arg with
            | .bool next => pure (acc || next)
            | _ => .error (.type "OR")) bit
          pure (.bool total)
        | _ => .error (.type "OR")

termination_by (room, sizeOf agg, 0)

def extremeAt (room : Nat) (checking : List String) (ctx : Ctx) (heading : Heading) (arg : Scalar)
    (members : List (List Value)) (wantMin : Bool) : Except RelError Value :=
  match members with
    | [] => .error (.arithmetic "empty aggregate")
    | t :: ts => do
      let first ← evalScalarAt room checking { ctx with image := some (heading, t) } arg
      ts.foldlM (fun best u => do
        let next ← evalScalarAt room checking { ctx with image := some (heading, u) } arg
        let order := cmpValue best next
        let replace := if wantMin then order == .gt else order == .lt
        pure (if replace then next else best)) first

termination_by (room, sizeOf arg, 1)

end

def evalRel (ctx : Ctx) (e : RelExpr) : Except RelError Relation :=
  evalRelAt ctx.types.length [] ctx e

def evalBool (ctx : Ctx) (e : BoolExpr) : Except RelError Bool :=
  evalBoolAt ctx.types.length [] ctx e

def evalScalar (ctx : Ctx) (e : Scalar) : Except RelError Value :=
  evalScalarAt ctx.types.length [] ctx e

def runIn (db : Db) (types : List TypeDecl) (e : RelExpr) : Except RelError Relation :=
  evalRel { Ctx.of db with types := types } e

def run (db : Db) (e : RelExpr) : Except RelError Relation :=
  runIn db [] e

def rowWhere (db : Db) (heading : Heading) (pred : BoolExpr) (drop : Bool)
    (types : List TypeDecl := []) : List (List Value) → Except RelError (List (List Value))
  | [] => pure []
  | t :: ts => do
    let hit ← evalBool
      { Ctx.of db with image := some (heading, t), types := types } pred
    let rest ← rowWhere db heading pred drop types ts
    pure (if hit == drop then rest else t :: rest)

def assignSets (db : Db) (heading : Heading) (sets : List (String × Scalar))
    (tuple : List Value) (types : List TypeDecl := []) : Except RelError (List Value) := do
  let ctx := { Ctx.of db with image := some (heading, tuple), types := types }
  let rec go (seen : List String) : List (String × Scalar) → Except RelError (List (Nat × Value))
    | [] => pure []
    | (name, s) :: rest => do
      if seen.contains name then
        .error (.type s!"duplicate attribute `{name}`")
      else
        match heading.find? name with
        | none => .error (.type s!"missing attribute `{name}`")
        | some (i, _) => do
          let v ← evalScalar ctx s
          pure ((i, v) :: (← go (name :: seen) rest))
  let pairs ← go [] sets
  pure (pairs.foldl (fun acc (i, v) => setAt acc i v) tuple)

inductive Delta where
  | union (e : RelExpr)
  | minus (e : RelExpr)

inductive Write where
  | assign (name : String) (expr : RelExpr)
  | insert (name : String) (expr : RelExpr)
  | delete (name : String) (pred : BoolExpr)
  | update (name : String) (pred : BoolExpr) (sets : List (String × Scalar))

mutual

def inlineFields (views : List (String × RelExpr)) (stack : List String) :
    List (String × Scalar) → Except RelError (List (String × Scalar))
  | [] => pure []
  | (n, s) :: rest => do
    pure ((n, ← inlineScalar views stack s) :: (← inlineFields views stack rest))
termination_by xs => (16 - stack.length, sizeOf xs)

def inlineRows (views : List (String × RelExpr)) (stack : List String) :
    List (List (String × Scalar)) → Except RelError (List (List (String × Scalar)))
  | [] => pure []
  | row :: rest => do
    pure ((← inlineFields views stack row) :: (← inlineRows views stack rest))
termination_by rows => (16 - stack.length, sizeOf rows)

def inlineExtend (views : List (String × RelExpr)) (stack : List String) :
    List (String × TypeRef × Scalar) → Except RelError (List (String × TypeRef × Scalar))
  | [] => pure []
  | (n, ty, s) :: rest => do
    pure ((n, ty, ← inlineScalar views stack s) :: (← inlineExtend views stack rest))
termination_by items => (16 - stack.length, sizeOf items)

def inlineAggs (views : List (String × RelExpr)) (stack : List String) :
    List Agg → Except RelError (List Agg)
  | [] => pure []
  | a :: rest => do
    pure ((← inlineAgg views stack a) :: (← inlineAggs views stack rest))
termination_by aggs => (16 - stack.length, sizeOf aggs)

def inlineArms (views : List (String × RelExpr)) (stack : List String) :
    List CaseArm → Except RelError (List CaseArm)
  | [] => pure []
  | a :: rest => do
    pure ((← inlineArm views stack a) :: (← inlineArms views stack rest))
termination_by arms => (16 - stack.length, sizeOf arms)

def inlineRel (views : List (String × RelExpr)) (stack : List String)
    (e : RelExpr) : Except RelError RelExpr := do
  match e with
    | .var name =>
      if stack.contains name then .error (.type "recursive view")
      else
        match views.find? fun p => p.1 == name with
        | none => pure (.var name)
        | some (_, body) =>
          if stack.length ≥ 16 then .error (.limits "plan")
          else inlineRel views (name :: stack) body
    | .dee => pure .dee
    | .dum => pure .dum
    | .current => pure .current
    | .literal heading rows => do
      pure (.literal heading (← inlineRows views stack rows))
    | .letIn name value body =>
      pure (.letIn name (← inlineRel views stack value)
        (← inlineRel views stack body))
    | .project input cols => pure (.project (← inlineRel views stack input) cols)
    | .rename input pairs => pure (.rename (← inlineRel views stack input) pairs)
    | .restrict input pred =>
      pure (.restrict (← inlineRel views stack input)
        (← inlineBool views stack pred))
    | .join a b =>
      pure (.join (← inlineRel views stack a) (← inlineRel views stack b))
    | .times a b =>
      pure (.times (← inlineRel views stack a) (← inlineRel views stack b))
    | .union a b =>
      pure (.union (← inlineRel views stack a) (← inlineRel views stack b))
    | .minus a b =>
      pure (.minus (← inlineRel views stack a) (← inlineRel views stack b))
    | .intersect a b =>
      pure (.intersect (← inlineRel views stack a) (← inlineRel views stack b))
    | .matching a b =>
      pure (.matching (← inlineRel views stack a) (← inlineRel views stack b))
    | .notMatching a b =>
      pure (.notMatching (← inlineRel views stack a) (← inlineRel views stack b))
    | .extend input items => do
      pure (.extend (← inlineRel views stack input) (← inlineExtend views stack items))
    | .summarize input byAttrs aggs => do
      pure (.summarize (← inlineRel views stack input) byAttrs (← inlineAggs views stack aggs))
    | .group input cols asName =>
      pure (.group (← inlineRel views stack input) cols asName)
    | .ungroup input attr => pure (.ungroup (← inlineRel views stack input) attr)
    | .wrap input cols asName =>
      pure (.wrap (← inlineRel views stack input) cols asName)
    | .unwrap input attr => pure (.unwrap (← inlineRel views stack input) attr)
    | .top input from_ to_ byAttrs ord =>
      pure (.top (← inlineRel views stack input)
        (← inlineScalar views stack from_)
        (← inlineScalar views stack to_) byAttrs ord)

termination_by (16 - stack.length, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals decreasing_tactic

def inlineAgg (views : List (String × RelExpr)) (stack : List String) :
    Agg → Except RelError Agg
  | .count n => pure (.count n)
  | .sum n arg ty => do pure (.sum n (← inlineScalar views stack arg) ty)
  | .min n arg ty => do pure (.min n (← inlineScalar views stack arg) ty)
  | .max n arg ty => do pure (.max n (← inlineScalar views stack arg) ty)
  | .and n arg => do pure (.and n (← inlineScalar views stack arg))
  | .or n arg => do pure (.or n (← inlineScalar views stack arg))

termination_by a => (16 - stack.length, sizeOf a)

def inlineBool (views : List (String × RelExpr)) (stack : List String)
    (e : BoolExpr) : Except RelError BoolExpr := do
  match e with
    | .lit b => pure (.lit b)
    | .not p => pure (.not (← inlineBool views stack p))
    | .and p q =>
      pure (.and (← inlineBool views stack p) (← inlineBool views stack q))
    | .or p q =>
      pure (.or (← inlineBool views stack p) (← inlineBool views stack q))
    | .cmp a op b =>
      pure (.cmp (← inlineScalar views stack a) op (← inlineScalar views stack b))
    | .relCmp a op b =>
      pure (.relCmp (← inlineRel views stack a) op (← inlineRel views stack b))
    | .exists_ body => pure (.exists_ (← inlineRel views stack body))
    | .startsWith a b =>
      pure (.startsWith (← inlineScalar views stack a) (← inlineScalar views stack b))
    | .is_ scrutinee ty args variant =>
      pure (.is_ (← inlineScalar views stack scrutinee) ty args variant)
    | .case_ scrutinee arms =>
      pure (.case_ (← inlineScalar views stack scrutinee)
        (← inlineArms views stack arms))

termination_by (16 - stack.length, sizeOf e)

def inlineScalar (views : List (String × RelExpr)) (stack : List String)
    (e : Scalar) : Except RelError Scalar := do
  match e with
    | .attr name => pure (.attr name)
    | .attrQ qual name => pure (.attrQ qual name)
    | .lit value => pure (.lit value)
    | .param index => pure (.param index)
    | .paramName name => pure (.paramName name)
    | .neg arg => pure (.neg (← inlineScalar views stack arg))
    | .bin op a b =>
      pure (.bin op (← inlineScalar views stack a) (← inlineScalar views stack b))
    | .ite cond then_ else_ =>
      pure (.ite (← inlineBool views stack cond)
        (← inlineScalar views stack then_) (← inlineScalar views stack else_))
    | .selector ty arg => pure (.selector ty (← inlineScalar views stack arg))
    | .the arg => pure (.the (← inlineScalar views stack arg))
    | .cast arg ty => pure (.cast (← inlineScalar views stack arg) ty)
    | .construct ty args variant fields => do
      let fields ← inlineFields views stack fields
      pure (.construct ty args variant fields)
    | .case_ scrutinee arms =>
      pure (.case_ (← inlineScalar views stack scrutinee)
        (← inlineArms views stack arms))
    | .tupleLit fields => do
      let fields ← inlineFields views stack fields
      pure (.tupleLit fields)
    | .rel body => pure (.rel (← inlineRel views stack body))

termination_by (16 - stack.length, sizeOf e)

def inlineArm (views : List (String × RelExpr)) (stack : List String) :
    CaseArm → Except RelError CaseArm
  | .scalar pat guard body => do
    let guard ← match guard with
      | none => pure none
      | some pred => pure (some (← inlineBool views stack pred))
    pure (.scalar pat guard (← inlineScalar views stack body))
  | .bool pat guard body => do
    let guard ← match guard with
      | none => pure none
      | some pred => pure (some (← inlineBool views stack pred))
    pure (.bool pat guard (← inlineBool views stack body))

termination_by arm => (16 - stack.length, sizeOf arm)

end

def inlineWrite (views : List (String × RelExpr)) : Write → Except RelError Write
  | .assign name e => do pure (.assign name (← inlineRel views [] e))
  | .insert name e => do pure (.insert name (← inlineRel views [] e))
  | .delete name pred => do pure (.delete name (← inlineBool views [] pred))
  | .update name pred sets => do
    let sets ← sets.mapM fun (n, s) => do pure (n, ← inlineScalar views [] s)
    pure (.update name (← inlineBool views [] pred) sets)

def inlineWrites (views : List (String × RelExpr)) (writes : List Write) :
    Except RelError (List Write) :=
  writes.mapM (inlineWrite views)

mutual

def mentionsRel (name : String) : RelExpr → Bool
  | .var n => n == name
  | .dee | .dum | .current => false
  | .literal _ rows => mentionsRows name rows
  | .letIn _ value body => mentionsRel name value || mentionsRel name body
  | .project input _ | .rename input _ | .group input _ _ | .ungroup input _
  | .wrap input _ _ | .unwrap input _ => mentionsRel name input
  | .restrict input pred => mentionsRel name input || mentionsBool name pred
  | .join a b | .times a b | .union a b | .minus a b | .intersect a b
  | .matching a b | .notMatching a b => mentionsRel name a || mentionsRel name b
  | .extend input items => mentionsRel name input || mentionsExtend name items
  | .summarize input _ aggs => mentionsRel name input || mentionsAggs name aggs
  | .top input from_ to_ _ _ =>
    mentionsRel name input || mentionsScalar name from_ || mentionsScalar name to_
termination_by e => sizeOf e

def mentionsRows (name : String) : List (List (String × Scalar)) → Bool
  | [] => false
  | row :: rest => mentionsFields name row || mentionsRows name rest
termination_by xs => sizeOf xs

def mentionsFields (name : String) : List (String × Scalar) → Bool
  | [] => false
  | (_, s) :: rest => mentionsScalar name s || mentionsFields name rest
termination_by xs => sizeOf xs

def mentionsExtend (name : String) : List (String × TypeRef × Scalar) → Bool
  | [] => false
  | (_, _, s) :: rest => mentionsScalar name s || mentionsExtend name rest
termination_by xs => sizeOf xs

def mentionsAggs (name : String) : List Agg → Bool
  | [] => false
  | .count _ :: rest => mentionsAggs name rest
  | .sum _ arg _ :: rest | .min _ arg _ :: rest | .max _ arg _ :: rest
  | .and _ arg :: rest | .or _ arg :: rest => mentionsScalar name arg || mentionsAggs name rest
termination_by xs => sizeOf xs

def mentionsBool (name : String) : BoolExpr → Bool
  | .lit _ => false
  | .not p => mentionsBool name p
  | .and p q | .or p q => mentionsBool name p || mentionsBool name q
  | .cmp a _ b | .startsWith a b => mentionsScalar name a || mentionsScalar name b
  | .relCmp a _ b => mentionsRel name a || mentionsRel name b
  | .exists_ body => mentionsRel name body
  | .is_ scrutinee _ _ _ => mentionsScalar name scrutinee
  | .case_ scrutinee arms => mentionsScalar name scrutinee || mentionsArms name arms
termination_by e => sizeOf e

def mentionsArms (name : String) : List CaseArm → Bool
  | [] => false
  | arm :: rest => mentionsArm name arm || mentionsArms name rest
termination_by xs => sizeOf xs

def mentionsScalar (name : String) : Scalar → Bool
  | .attr _ | .attrQ _ _ | .lit _ | .param _ | .paramName _ => false
  | .neg arg | .selector _ arg | .the arg | .cast arg _ => mentionsScalar name arg
  | .bin _ a b => mentionsScalar name a || mentionsScalar name b
  | .ite cond a b => mentionsBool name cond || mentionsScalar name a || mentionsScalar name b
  | .construct _ _ _ fields | .tupleLit fields => mentionsFields name fields
  | .case_ scrutinee arms => mentionsScalar name scrutinee || mentionsArms name arms
  | .rel body => mentionsRel name body
termination_by e => sizeOf e

def mentionsArm (name : String) : CaseArm → Bool
  | .scalar _ guard body =>
    (match guard with | none => false | some g => mentionsBool name g) || mentionsScalar name body
  | .bool _ guard body =>
    (match guard with | none => false | some g => mentionsBool name g) || mentionsBool name body
termination_by e => sizeOf e

end

/-- `R := R UNION expr` and `R := R MINUS expr` only, with `R` written as that relvar. -/
def deltaOf (name : String) : RelExpr → Option Delta
  | .union (.var n) e => if n == name then some (.union e) else none
  | .minus (.var n) e => if n == name then some (.minus e) else none
  | _ => none

def load (db : Db) (name : String) : Except RelError RelVar :=
  match db.get name with
  | some v => pure v
  | none => .error (.type s!"relation `{name}`")

def stageAssign (db : Db) (name : String) (e : RelExpr) (types : List TypeDecl := []) :
    Except RelError (String × RelVar) := do
  let stored ← load db name
  let ords ← keyOrds stored.body.heading stored.key
  match deltaOf name e with
  | some (.union rhs) => do
    let extra ← runIn db types rhs
    let rows ← alignAll extra stored.body.heading
    let merged ← addUnion ords stored.body.tuples rows
    guardKeys stored merged
    let body ← Relation.tryNew stored.body.heading merged
    pure (name, { stored with body })
  | some (.minus rhs) => do
    let extra ← runIn db types rhs
    let rows ← alignAll extra stored.body.heading
    let body ← Relation.tryNew stored.body.heading (dropEqual stored.body.tuples rows)
    pure (name, { stored with body })
  | none => do
    let extra ← runIn db types e
    let rows ← alignAll extra stored.body.heading
    guardKeys stored rows
    let body ← Relation.tryNew stored.body.heading rows
    pure (name, { stored with body })

def stageInsert (db : Db) (name : String) (e : RelExpr) (types : List TypeDecl := []) :
    Except RelError (String × RelVar) := do
  let stored ← load db name
  let ords ← keyOrds stored.body.heading stored.key
  let extra ← runIn db types e
  let rows ← alignAll extra stored.body.heading
  let merged ← addInsert ords stored.body.tuples rows
  guardKeys stored merged
  let body ← Relation.tryNew stored.body.heading merged
  pure (name, { stored with body })

def stageDelete (db : Db) (name : String) (pred : BoolExpr) (types : List TypeDecl := []) :
    Except RelError (String × RelVar) := do
  let stored ← load db name
  let kept ← rowWhere db stored.body.heading pred true types stored.body.tuples
  let body ← Relation.tryNew stored.body.heading kept
  pure (name, { stored with body })

def stageUpdate (db : Db) (name : String) (pred : BoolExpr) (sets : List (String × Scalar))
    (types : List TypeDecl := []) : Except RelError (String × RelVar) := do
  let stored ← load db name
  let rec go : List (List Value) → Except RelError (List (List Value))
    | [] => pure []
    | t :: ts => do
      let hit ← evalBool
        { Ctx.of db with image := some (stored.body.heading, t), types := types } pred
      let next ← if hit then assignSets db stored.body.heading sets t types else pure t
      pure (next :: (← go ts))
  let rows ← go stored.body.tuples
  guardKeys stored rows
  let body ← Relation.tryNew stored.body.heading rows
  pure (name, { stored with body })

def stageOne (db : Db) (types : List TypeDecl := []) : Write → Except RelError (String × RelVar)
  | .assign name e => stageAssign db name e types
  | .insert name e => stageInsert db name e types
  | .delete name pred => stageDelete db name pred types
  | .update name pred sets => stageUpdate db name pred sets types

/-- Stage every arm against `db`. A failure returns no catalog. -/
def stageAll (db : Db) (types : List TypeDecl := []) : List Write → Except RelError (List (String × RelVar))
  | [] => pure []
  | w :: ws => do
    let one ← stageOne db types w
    let rest ← stageAll db types ws
    if rest.any fun p => p.1 == one.1 then
      .error (.type "duplicate target")
    else
      pure (one :: rest)

def install (db : Db) : List (String × RelVar) → Db
  | [] => db
  | (name, v) :: rest => install (db.set name v) rest

/-- Run one statement. Several arms are simultaneous. One target returns that relvar; several return `DUM`. -/
def execIn (db : Db) (types : List TypeDecl) (writes : List Write) :
    Except RelError (Db × Relation) := do
  let staged ← stageAll db types writes
  let db' := install db staged
  match staged with
  | [(_, v)] => pure (db', v.body)
  | _ => pure (db', dumRel)

def exec (db : Db) (writes : List Write) : Except RelError (Db × Relation) :=
  execIn db [] writes

def declare (db : Db) (name : String) (heading : Heading) (key : List String)
    (tuples : List (List Value)) : Except RelError Db := do
  if db.vars.length ≥ 10000 then .error (.limits "relations") else
  let _ ← headingOf heading.attrs
  let ords ← keyOrds heading key
  checkKeys ords tuples
  let body ← Relation.tryNew heading tuples
  pure (db.set name { body := body, key := key })

/-- Several candidate keys. The first is the clustered key. -/
def declareRel (db : Db) (name : String) (heading : Heading) (keys : List (List String))
    (tuples : List (List Value)) : Except RelError Db := do
  if db.vars.length ≥ 10000 then .error (.limits "relations") else
  match keys with
  | [] => .error (.type "a relation needs a key")
  | key :: _ => do
    let _ ← headingOf heading.attrs
    let body ← Relation.tryNew heading tuples
    let stored : RelVar := { body := body, key := key, keys := keys }
    guardKeys stored tuples
    pure (db.set name stored)

def builtinType (name : String) : Bool :=
  name == "Bool" || name == "Int" || name == "Text" || name == "Bytes" || name == "Option"

/-!
Checks of the rels rules. These are the distinctions from a bag of positional rows.
-/

private def intH (names : List String) : Heading :=
  { attrs := names.map fun n => (n, intTy) }

private def textIntH : Heading :=
  { attrs := [("city", textTy), ("n", intTy)] }

private def swappedH : Heading :=
  { attrs := [("n", intTy), ("city", textTy)] }

private def litPair (city : String) (n : Int) : RelExpr :=
  .literal (some textIntH) [[("city", .lit (.text city)), ("n", .lit (.int n))]]

private def okCount (r : Except RelError Relation) (n : Nat) : Bool :=
  match r with
  | .ok rel => rel.tuples.length == n
  | .error _ => false

private def isArith (r : Except RelError α) : Bool :=
  match r with
  | .error (.arithmetic _) => true
  | _ => false

private def isConstraint (r : Except RelError α) : Bool :=
  match r with
  | .error (.constraint _) => true
  | _ => false

private def isType (r : Except RelError α) : Bool :=
  match r with
  | .error (.type _) => true
  | _ => false

private def boom : BoolExpr :=
  .cmp (.bin .div (.lit (.int 1)) (.lit (.int 0))) .eq (.lit (.int 0))

#guard
  match run Db.empty .dee with
  | .ok rel => rel.tuples.length == 1
  | _ => false

#guard
  match run Db.empty .dum with
  | .ok rel => rel.tuples.length == 0
  | _ => false

#guard
  match run Db.empty (litPair "London" 1), run Db.empty
      (.literal (some swappedH) [[("n", .lit (.int 1)), ("city", .lit (.text "London"))]]) with
  | .ok a, .ok b => a.setEq b
  | _, _ => false

#guard
  okCount (run Db.empty (.union (litPair "London" 1) (litPair "London" 1))) 1

#guard
  match evalBool (Ctx.of Db.empty) (.and (.lit false) boom) with
  | .ok false => true
  | _ => false

#guard isArith (evalBool (Ctx.of Db.empty) (.and boom (.lit false)))

#guard
  match evalScalar (Ctx.of Db.empty)
      (.ite (.lit false) (.bin .div (.lit (.int 1)) (.lit (.int 0))) (.lit (.int 3))) with
  | .ok (.int 3) => true
  | _ => false

#guard
  okCount (run Db.empty (.restrict (.literal (some (intH ["n"])) []) boom)) 0

#guard
  isArith (run Db.empty (.letIn "unused"
    (.restrict (.literal (some (intH ["n"])) [[("n", .lit (.int 1))]]) boom) .dee))

#guard
  match run Db.empty (.summarize (.literal (some (intH ["n"])) []) [] [.count "c"]) with
  | .ok rel => rel.tuples == [[.int 0]]
  | _ => false

#guard
  isArith (run Db.empty (.summarize (.literal (some (intH ["n"])) []) []
    [.sum "s" (.attr "n") intTy]))

private def suppliers : RelExpr :=
  .literal (some { attrs := [("sno", intTy), ("city", textTy)] })
    [ [("sno", .lit (.int 1)), ("city", .lit (.text "London"))]
    , [("sno", .lit (.int 2)), ("city", .lit (.text "Paris"))] ]

private def parts : RelExpr :=
  .literal (some { attrs := [("pno", intTy), ("city", textTy)] })
    [[("pno", .lit (.int 10)), ("city", .lit (.text "London"))]]

#guard okCount (run Db.empty (.join suppliers parts)) 1

#guard okCount (run Db.empty (.matching suppliers parts)) 1

#guard okCount (run Db.empty (.notMatching suppliers parts)) 1

#guard isType (run Db.empty (.times suppliers parts))

private def oneCol (name : String) (n : Int) : Except RelError Db :=
  declare Db.empty name (intH ["n"]) ["n"] [[.int n]]

#guard
  match oneCol "R" 1, oneCol "S" 2 with
  | .ok rdb, .ok sdb =>
    match rdb.get "R", sdb.get "S" with
    | some rv, some sv =>
      match exec { vars := [("R", rv), ("S", sv)] }
          [.assign "R" (.var "S"), .assign "S" (.var "R")] with
      | .ok (db, _) =>
        match db.get "R", db.get "S" with
        | some r, some s => r.body.tuples == [[.int 2]] && s.body.tuples == [[.int 1]]
        | _, _ => false
      | _ => false
    | _, _ => false
  | _, _ => false

#guard
  match oneCol "R" 1 with
  | .ok db =>
    isConstraint (exec db [.insert "R" (.literal (some (intH ["n"])) [[("n", .lit (.int 1))]])])
      &&
    match exec db [.assign "R" (.union (.var "R")
        (.literal (some (intH ["n"])) [[("n", .lit (.int 1))]]))] with
    | .ok (_, rel) => rel.tuples == [[.int 1]]
    | _ => false
  | _ => false

#guard
  match declare Db.empty "R" (intH ["k", "v"]) ["k"] [[.int 1, .int 10]] with
  | .ok db =>
    isConstraint (exec db [.assign "R" (.literal (some (intH ["k", "v"]))
      [ [("k", .lit (.int 1)), ("v", .lit (.int 10))]
      , [("k", .lit (.int 1)), ("v", .lit (.int 11))] ])])
  | _ => false

#guard
  match declare Db.empty "R" (intH ["k", "v"]) ["k"] [[.int 1, .int 10]] with
  | .ok db =>
    isConstraint (exec db [.assign "R" (.union (.var "R")
      (.literal (some (intH ["k", "v"])) [[("k", .lit (.int 1)), ("v", .lit (.int 11))]]))])
  | _ => false

#guard
  match declare Db.empty "R" (intH ["n"]) ["n"] [[.int 1], [.int 2]] with
  | .ok db =>
    match exec db [.assign "R" (.var "S"), .assign "S" (.literal (some (intH ["n"])) [])] with
    | .error (.type _) =>
      match db.get "R" with
      | some v => v.body.tuples == [[.int 1], [.int 2]]
      | none => false
    | _ => false
  | _ => false

#guard
  match run Db.empty (.group
      (.literal (some (intH ["k", "v"]))
        [ [("k", .lit (.int 1)), ("v", .lit (.int 10))]
        , [("k", .lit (.int 1)), ("v", .lit (.int 11))]
        , [("k", .lit (.int 2)), ("v", .lit (.int 20))] ])
      ["v"] "vs") with
  | .ok rel => rel.tuples.length == 2
  | _ => false

#guard
  match evalScalar (Ctx.of Db.empty)
      (.bin .div (.lit (.int (-3))) (.lit (.int 2))) with
  | .ok (.int (-1)) => true
  | _ => false

#guard isArith (evalScalar (Ctx.of Db.empty) (.neg (.lit (.int i64Min))))

#guard
  match evalBool (Ctx.of Db.empty)
      (.startsWith (.lit (.text "London")) (.lit (.text "Lon"))) with
  | .ok true => true
  | _ => false

#guard
  match evalScalar (Ctx.of Db.empty)
      (.case_ (.lit (.int 1))
        [ .scalar (.bind "n") none (.attr "n")
        , .scalar .wild none (.bin .div (.lit (.int 1)) (.lit (.int 0))) ]) with
  | .ok (.int 1) => true
  | _ => false

private def posTy : TypeDecl :=
  .possrep "Pos" intTy (some (.cmp (.attr "value") .gt (.lit (.int 0))))

#guard
  match evalScalar { Ctx.of Db.empty with types := [posTy] }
      (.selector "Pos" (.lit (.int 0))) with
  | .error (.constraint _) => true
  | _ => false

#guard
  match evalScalar { Ctx.of Db.empty with types := [posTy] }
      (.selector "Pos" (.lit (.int 2))) with
  | .ok (.nominal "Pos" (.int 2)) => true
  | _ => false

#guard
  isArith (run Db.empty (.summarize (.literal (some (intH ["n"])) []) [] [.and "a" (.attr "n")]))

#guard
  isArith (run Db.empty (.summarize (.literal (some (intH ["n"])) []) [] [.or "o" (.attr "n")]))

#guard
  match declareRel Db.empty "R" (intH ["k", "v"]) [["k"], ["v"]]
      [[.int 1, .int 10], [.int 2, .int 10]] with
  | .error (.constraint msg) => msg == "duplicate key"
  | _ => false

#guard
  match evalScalar (Ctx.of Db.empty) (.attrQ "SP" "sno") with
  | .error (.unsupported _) => true
  | _ => false

end Algebra

end Web.Rel
