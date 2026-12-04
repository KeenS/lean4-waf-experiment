/-
A relational store.

`Web.Rel.Algebra` is the relation layer. It follows rels: a relation is a
set of named tuples, headings compare by name and type, and attribute order
is not equality. `UNION` drops duplicates. `INSERT` is a write that rejects
a repeated key. Assignment of `R UNION expr` or `R MINUS expr` is the
idempotent update. A multiple assignment reads every right-hand side from
the catalog before the statement. There is no SQL `NULL`.

`Query` is the typed row language the application embeds. A missing
attribute there is `Option`: `none` equals `none`, and it does not equal
`some a`. Combinators build a `Query`. They do not return row lists.
`Catalog.eval` interprets an expression, and `Catalog.write` /
`Catalog.assign` store it in the byte catalog. `write` also commits those
bytes into `Catalog.file`, the rels page file and write-ahead log.
`Format.readSnapshot` reads that commit back. `Query.insert` adds one row
to a set. It is not rels `INSERT`.

`beginTxn` opens the one transaction. A failed statement leaves that
transaction where it was. `script` and `transaction` publish `committed`
only when they succeed. `crash` keeps `committed` and drops the open
transaction. A second `beginTxn` is `busy`.
-/

import Web.Persist.Algebra
import Web.Persist.Txn
import Web.Persist.Codec
import Web.Persist.Format

namespace Web

namespace Rel

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  suffices ∀ n, ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup from
    this l.length l (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l hl
    have hempty : l = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst hempty
    simp [List.eraseDups_nil]
  | succ n ih =>
    intro l hl
    cases l with
    | nil =>
      simp [List.eraseDups_nil]
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      constructor
      · intro hmem
        have hmem := List.mem_eraseDups.mp hmem
        obtain ⟨_, hp⟩ := List.mem_filter.mp hmem
        rw [Bool.not_eq_true'] at hp
        rw [beq_eq_false_iff_ne] at hp
        exact hp rfl
      · have hlen : as.length ≤ n := by
          have : as.length + 1 ≤ n + 1 := by
            simpa [List.length_cons] using hl
          exact Nat.le_of_succ_le_succ this
        exact ih (as.filter fun b => !(b == a))
          (Nat.le_trans (List.length_filter_le (fun b => !(b == a)) as) hlen)

theorem eraseDups_eq_self {α : Type} [BEq α] [LawfulBEq α] {l : List α}
    (h : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => simp [List.eraseDups_nil]
  | cons a as ih =>
    rw [List.eraseDups_cons]
    have ⟨ha, has⟩ := List.nodup_cons.mp h
    have hfilter : (as.filter fun b => !(b == a)) = as := by
      rw [List.filter_eq_self]
      intro b hb
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro heq
      exact ha (heq ▸ hb)
    rw [hfilter]
    exact congrArg (fun as => a :: as) (ih has)

theorem nodup_map_injective {α β : Type} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.Pairwise.map f
    (fun a b (hne : a ≠ b) => fun (heq : f a = f b) => hne (hf a b heq)) h

/-- An expression in the relational algebra. Constructors build the tree.
Evaluating it is `Catalog.eval`. -/
inductive Query : Type → Type 1 where
  | ofList {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : Query α
  | restrict {α : Type} (q : Query α) (p : α → Bool) : Query α
  | project {α β : Type} [BEq β] [LawfulBEq β] (q : Query α) (f : α → β) : Query β
  | rename {α β : Type} (q : Query α) (f : α → β)
      (hf : ∀ a b, f a = f b → a = b) : Query β
  | extend {α β : Type} (q : Query α) (f : α → β) : Query (α × β)
  | union {α : Type} [BEq α] [LawfulBEq α] (q r : Query α) : Query α
  | minus {α : Type} [BEq α] [LawfulBEq α] (q r : Query α) : Query α
  | intersect {α : Type} [BEq α] [LawfulBEq α] (q r : Query α) : Query α
  | join {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
      (q : Query α) (r : Query β) (ok : α → β → Bool) : Query (α × β)
  | insert {α : Type} [BEq α] [LawfulBEq α] (q : Query α) (t : α) : Query α
  | delete {α : Type} (q : Query α) (p : α → Bool) : Query α
  | update {α : Type} [BEq α] [LawfulBEq α] (q : Query α) (p : α → Bool)
      (f : α → α) : Query α
  /-- The rows currently stored under `name`. -/
  | relvar {α : Type} [BEq α] [LawfulBEq α] (name : String) (c : Codec α) : Query α
  /-- One new row whose key is the number of rows in `q`. -/
  | atCount {α : Type} (q : Query (Nat × α)) (a : α) : Query (Nat × α)
  /-- One row: the next key of `q`. `0` when `q` is empty, and one past every
  key it denotes otherwise. -/
  | atFresh {α : Type} (q : Query (Nat × α)) : Query Nat
  /-- The number of rows `q` denotes, as a one-row relation. -/
  | count {α : Type} (q : Query α) : Query Nat
  /-- `yes` when `flag` has a row, and `no` when `flag` is empty. -/
  | pick {α β : Type} (flag : Query β) (yes no : Query α) : Query α

export Query (ofList restrict project rename extend union minus intersect join
  insert delete update relvar atCount atFresh count pick)

/-- `[1]` when `q` denotes one row, and empty otherwise. -/
def singular {α : Type} (q : Query α) : Query Nat :=
  restrict (count q) (fun n => n == 1)

/-- A relvar: the rows last stored under `name`. -/
structure Var (α : Type) where
  name : String
  rows : List α
  nodup : rows.Nodup

namespace Var

/-- A snapshot of this variable's rows. A live reference is `relvar`. -/
def query {α : Type} [BEq α] [LawfulBEq α] (v : Var α) : Query α :=
  ofList v.rows

end Var

/-- The first saved bytes stored under `name`. -/
def fetch : List (String × List UInt8) → String → Option (List UInt8)
  | [], _ => none
  | (n, bs) :: rest, name => if n == name then some bs else fetch rest name

theorem fetch_head (name : String) (bytes : List UInt8)
    (rest : List (String × List UInt8)) :
    fetch ((name, bytes) :: rest) name = some bytes := by
  unfold fetch
  rw [ite_eq_left (beq_self_eq_true name)]

theorem fetch_skip {n name : String} {bytes : List UInt8}
    {rest : List (String × List UInt8)} (h : ¬ ((n == name) = true)) :
    fetch ((n, bytes) :: rest) name = fetch rest name := by
  rw [fetch.eq_2, ite_eq_right h]

theorem not_beq_symm {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : ¬ ((a == b) = true)) : ¬ ((b == a) = true) := by
  intro hb
  exact h ((beq_iff_eq).mpr ((beq_iff_eq).mp hb).symm)

/-- Dropping every entry of `drop` does not hide `name`. -/
theorem fetch_filter_ne (entries : List (String × List UInt8)) (name drop : String)
    (h : ¬ ((name == drop) = true)) :
    fetch (entries.filter fun e => !(e.1 == drop)) name = fetch entries name := by
  induction entries with
  | nil =>
    simp [fetch, List.filter_nil]
  | cons e es ih =>
    cases e with
    | mk n bs =>
      by_cases hn : (n == drop) = true
      · have hdrop : ¬ ((!(n == drop)) = true) := by
          intro htrue
          rw [Bool.not_eq_true'] at htrue
          rw [hn] at htrue
          exact Bool.false_ne_true htrue.symm
        rw [List.filter_cons_of_neg
          (p := fun (e : String × List UInt8) => !(e.1 == drop)) hdrop]
        have hskip : ¬ ((n == name) = true) := by
          intro ht
          have hnEq : n = drop := (beq_iff_eq).mp hn
          have hname : n = name := (beq_iff_eq).mp ht
          exact h ((beq_iff_eq).mpr (hname ▸ hnEq))
        rw [fetch_skip hskip]
        exact ih
      · have hkeep : (!(n == drop)) = true := by
          cases hb : (n == drop) with
          | true => exact absurd hb hn
          | false => rfl
        rw [List.filter_cons_of_pos
          (p := fun (e : String × List UInt8) => !(e.1 == drop)) hkeep]
        rw [fetch.eq_2, fetch.eq_2]
        by_cases ht : (n == name) = true
        · rw [ite_eq_left ht, ite_eq_left ht]
        · rw [ite_eq_right ht, ite_eq_right ht]
          exact ih

/-- `none` equals `none`. -/
theorem none_beq_none {α : Type} [BEq α] [LawfulBEq α] :
    ((none : Option α) == none) = true :=
  beq_self_eq_true none

/-- `some a` equals `some b` exactly when `a` equals `b`. -/
theorem some_beq_iff {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((some a == some b) = true) ↔ a = b := by
  constructor
  · intro h
    injection LawfulBEq.eq_of_beq h
  · intro h
    subst h
    exact beq_self_eq_true (some a)

/-- `none` does not equal `some a`. -/
theorem none_beq_some {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ((none : Option α) == some a) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  cases h

theorem mem_minus {α : Type} [BEq α] [LawfulBEq α] {q s : List α} {a : α} :
    a ∈ q.filter (fun t => !(s.any fun b => b == t)) ↔ a ∈ q ∧ a ∉ s := by
  rw [List.mem_filter]
  constructor
  · intro ⟨hq, hp⟩
    refine ⟨hq, ?_⟩
    intro hs
    have hfalse : s.any (fun b => b == a) = false := by
      rw [← Bool.not_eq_true']
      exact hp
    exact (List.any_eq_false.mp hfalse) a hs (beq_self_eq_true a)
  · intro ⟨hq, hs⟩
    refine ⟨hq, ?_⟩
    rw [Bool.not_eq_true', List.any_eq_false]
    intro b hb heq
    exact hs (LawfulBEq.eq_of_beq heq ▸ hb)

theorem mem_intersect {α : Type} [BEq α] [LawfulBEq α] {q s : List α} {a : α} :
    a ∈ q.filter (fun t => s.any fun b => b == t) ↔ a ∈ q ∧ a ∈ s := by
  rw [List.mem_filter]
  constructor
  · intro ⟨hq, hp⟩
    obtain ⟨b, hb, heq⟩ := List.any_eq_true.mp hp
    exact ⟨hq, LawfulBEq.eq_of_beq heq ▸ hb⟩
  · intro ⟨hq, hs⟩
    exact ⟨hq, List.any_eq_true.mpr ⟨a, hs, beq_self_eq_true a⟩⟩

/-- The next key of `rows`: `0` when `rows` is empty, and one past the greatest
key otherwise. A key still present is never chosen. -/
def freshKey {α : Type} : List (Nat × α) → Nat
  | [] => 0
  | p :: ps => max (p.1 + 1) (freshKey ps)

theorem freshKey_mem {α : Type} {rows : List (Nat × α)} {p : Nat × α}
    (hp : p ∈ rows) : p.1 < freshKey rows := by
  induction rows with
  | nil =>
    exact absurd hp List.not_mem_nil
  | cons q qs ih =>
    simp [freshKey]
    cases List.mem_cons.mp hp with
    | inl heq =>
      rw [heq]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self q.1)
        (Nat.le_max_left (q.1 + 1) (freshKey qs))
    | inr htail =>
      exact Nat.lt_of_lt_of_le (ih htail) (Nat.le_max_right (q.1 + 1) (freshKey qs))

/-- Named relvars, newest write first.
`file` is the rels page file and write-ahead log of `entries`. -/
structure Catalog where
  entries : List (String × List UInt8)
  file : Web.Persist.Format.Image := Web.Persist.Format.blank

namespace Catalog

def empty : Catalog where
  entries := []

/-- Load the relvar `name`. The rows are duplicate-free. -/
def read {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) : Option (Var α) :=
  (fetch cat.entries name).bind fun bs =>
    (loadExact (listCodec c) bs).map fun xs =>
      { name := name, rows := xs.eraseDups, nodup := nodup_eraseDups xs }

/-- Rows under `name`. A missing or undecodable relvar is `[]`. -/
def readList {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) : List α :=
  match fetch cat.entries name with
  | none => []
  | some bs =>
    match loadExact (listCodec c) bs with
    | none => []
    | some xs => xs.eraseDups

theorem readList_nodup {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) : (readList cat c name).Nodup := by
  unfold readList
  split
  · exact List.nodup_nil
  · split
    · exact List.nodup_nil
    · exact nodup_eraseDups _

/-- A successful `read` and `readList` are the same rows. -/
theorem readList_of_read {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) {rows : List α}
    (h : (cat.read c name).map (·.rows) = some rows) :
    readList cat c name = rows := by
  unfold read at h
  unfold readList
  cases hf : fetch cat.entries name with
  | none => simp [hf] at h
  | some bs =>
    cases hl : loadExact (listCodec c) bs with
    | none => simp [hf, hl] at h
    | some xs =>
      simp [hf, hl] at h
      simpa [hl] using h

/-- A failed `read` is an empty `readList`. -/
theorem readList_of_none {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (h : cat.read c name = none) : readList cat c name = [] := by
  unfold readList
  split
  · rfl
  · next bs hf =>
    split
    · rfl
    · next xs hl =>
      unfold read at h
      simp [hf, hl] at h

/-- The rows an expression denotes in this catalog.
This is the only interpreter. Combinators do not compute a list. -/
def eval {α : Type} (cat : Catalog) : Query α → List α
  | @Query.ofList _ _ _ xs => xs.eraseDups
  | @Query.restrict _ q p => (eval cat q).filter p
  | @Query.project _ _ _ _ q f => ((eval cat q).map f).eraseDups
  | @Query.rename _ _ q f _ => (eval cat q).map f
  | @Query.extend _ _ q f => (eval cat q).map fun a => (a, f a)
  | @Query.union _ _ _ q r => ((eval cat q) ++ (eval cat r)).eraseDups
  | @Query.minus _ _ _ q r =>
      (eval cat q).filter fun t => !((eval cat r).any fun b => b == t)
  | @Query.intersect _ _ _ q r =>
      (eval cat q).filter fun t => (eval cat r).any fun b => b == t
  | @Query.join _ _ _ _ _ _ q r ok =>
      ((eval cat q).flatMap fun a =>
        ((eval cat r).filter (ok a)).map fun b => (a, b)).eraseDups
  | @Query.insert _ _ _ q t =>
      if (eval cat q).any (fun a => a == t) = true then eval cat q else t :: eval cat q
  | @Query.delete _ q p => (eval cat q).filter fun a => !p a
  | @Query.update _ _ _ q p f =>
      ((eval cat q).map fun b => if p b then f b else b).eraseDups
  | @Query.relvar _ _ _ name c => readList cat c name
  | @Query.atCount _ q a => [((eval cat q).length, a)]
  | @Query.atFresh _ q => [freshKey (eval cat q)]
  | @Query.count _ q => [((eval cat q).length)]
  | @Query.pick _ _ flag yes no =>
    if (eval cat flag).isEmpty = true then eval cat no else eval cat yes

theorem eval_nodup {α : Type} (cat : Catalog) (q : Query α) : (cat.eval q).Nodup := by
  induction q with
  | ofList xs =>
    unfold eval
    exact nodup_eraseDups xs
  | restrict _ _ ih =>
    unfold eval
    exact List.Pairwise.filter _ ih
  | project _ _ _ =>
    unfold eval
    exact nodup_eraseDups _
  | rename _ f hf ih =>
    unfold eval
    exact nodup_map_injective f hf ih
  | extend _ f ih =>
    unfold eval
    exact nodup_map_injective (fun a => (a, f a)) (fun _ _ h => congrArg Prod.fst h) ih
  | union _ _ _ _ =>
    unfold eval
    exact nodup_eraseDups _
  | minus _ _ ih _ =>
    unfold eval
    exact List.Pairwise.filter _ ih
  | intersect _ _ ih _ =>
    unfold eval
    exact List.Pairwise.filter _ ih
  | join _ _ _ _ _ =>
    unfold eval
    exact nodup_eraseDups _
  | insert q t ih =>
    unfold eval
    by_cases hany : (cat.eval q).any (fun a => a == t) = true
    · rw [ite_eq_left hany]
      exact ih
    · rw [ite_eq_right hany]
      rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro ht
      exact hany (List.any_eq_true.mpr ⟨t, ht, beq_self_eq_true t⟩)
  | delete _ _ ih =>
    unfold eval
    exact List.Pairwise.filter _ ih
  | update _ _ _ _ =>
    unfold eval
    exact nodup_eraseDups _
  | relvar name c =>
    unfold eval
    exact readList_nodup cat c name
  | atCount _ _ _ =>
    unfold eval
    exact List.pairwise_singleton _ _
  | atFresh _ _ =>
    unfold eval
    exact List.pairwise_singleton _ _
  | count _ _ =>
    unfold eval
    exact List.pairwise_singleton _ _
  | pick _ _ _ _ ihy ihn =>
    unfold eval
    split
    · exact ihn
    · exact ihy

end Catalog

/-- A duplicate-free list is stored unchanged. -/
theorem ofList_rows {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (xs : List α)
    (h : xs.Nodup) : cat.eval (ofList xs) = xs := by
  simp [Catalog.eval, eraseDups_eq_self h]

theorem restrict_rows {α : Type} {cat : Catalog} (q : Query α) (p : α → Bool) :
    cat.eval (restrict q p) = (cat.eval q).filter p := by
  simp [Catalog.eval]

theorem project_rows {α β : Type} [BEq β] [LawfulBEq β] {cat : Catalog}
    (q : Query α) (f : α → β) :
    cat.eval (project q f) = ((cat.eval q).map f).eraseDups := by
  simp [Catalog.eval]

theorem rename_rows {α β : Type} {cat : Catalog} (q : Query α) (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) :
    cat.eval (rename q f hf) = (cat.eval q).map f := by
  simp [Catalog.eval]

theorem extend_rows {α β : Type} {cat : Catalog} (q : Query α) (f : α → β) :
    cat.eval (extend q f) = (cat.eval q).map (fun a => (a, f a)) := by
  simp [Catalog.eval]

theorem union_rows {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q r : Query α) :
    cat.eval (union q r) = ((cat.eval q) ++ (cat.eval r)).eraseDups := by
  simp [Catalog.eval]

theorem union_nodup {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q r : Query α)
    (h : ((cat.eval q) ++ (cat.eval r)).Nodup) :
    cat.eval (union q r) = (cat.eval q) ++ (cat.eval r) := by
  rw [union_rows, eraseDups_eq_self h]

theorem minus_rows {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q r : Query α) :
    cat.eval (minus q r) =
      (cat.eval q).filter (fun t => !((cat.eval r).any fun b => b == t)) := by
  simp [Catalog.eval]

theorem intersect_rows {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q r : Query α) :
    cat.eval (intersect q r) =
      (cat.eval q).filter (fun t => (cat.eval r).any fun b => b == t) := by
  simp [Catalog.eval]

theorem join_rows {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {cat : Catalog}
    (q : Query α) (r : Query β) (ok : α → β → Bool) :
    cat.eval (join q r ok) =
      ((cat.eval q).flatMap fun a =>
        ((cat.eval r).filter (ok a)).map fun b => (a, b)).eraseDups := by
  simp [Catalog.eval]

/-- `insert` keeps one copy. The branch is part of evaluation, not of the tree. -/
theorem insert_rows {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q : Query α) (t : α) :
    cat.eval (insert q t) =
      if (cat.eval q).any (fun a => a == t) = true then cat.eval q else t :: cat.eval q := by
  simp [Catalog.eval]

/-- A missing row is inserted at the front. -/
theorem insert_fresh {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q : Query α) (t : α)
    (h : t ∉ cat.eval q) : cat.eval (insert q t) = t :: cat.eval q := by
  simp only [Catalog.eval]
  have hnot : ¬ ((cat.eval q).any (fun a => a == t) = true) := by
    intro ht
    obtain ⟨b, hb, heqb⟩ := List.any_eq_true.mp ht
    exact h (LawfulBEq.eq_of_beq heqb ▸ hb)
  rw [ite_eq_right hnot]

/-- A row that is already present is not inserted again. -/
theorem insert_seen {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q : Query α) (t : α)
    (h : t ∈ cat.eval q) : cat.eval (insert q t) = cat.eval q := by
  simp only [Catalog.eval]
  have hany : (cat.eval q).any (fun a => a == t) = true :=
    List.any_eq_true.mpr ⟨t, h, beq_self_eq_true t⟩
  rw [ite_eq_left hany]

theorem delete_rows {α : Type} {cat : Catalog} (q : Query α) (p : α → Bool) :
    cat.eval (delete q p) = (cat.eval q).filter (fun a => !p a) := by
  simp [Catalog.eval]

theorem update_rows {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q : Query α)
    (p : α → Bool) (f : α → α) :
    cat.eval (update q p f) =
      ((cat.eval q).map (fun b => if p b then f b else b)).eraseDups := by
  simp [Catalog.eval]

theorem update_nodup {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (q : Query α)
    (p : α → Bool) (f : α → α)
    (h : ((cat.eval q).map (fun b => if p b then f b else b)).Nodup) :
    cat.eval (update q p f) = (cat.eval q).map (fun b => if p b then f b else b) := by
  rw [update_rows, eraseDups_eq_self h]

theorem relvar_rows {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog} (name : String)
    (c : Codec α) : cat.eval (relvar name c) = Catalog.readList cat c name := by
  simp [Catalog.eval]

theorem atCount_rows {α : Type} {cat : Catalog} (q : Query (Nat × α)) (a : α) :
    cat.eval (atCount q a) = [((cat.eval q).length, a)] := by
  simp [Catalog.eval]

theorem atFresh_rows {α : Type} {cat : Catalog} (q : Query (Nat × α)) :
    cat.eval (atFresh q) = [freshKey (cat.eval q)] := by
  simp [Catalog.eval]

/-- `extend` of one fresh key is the row `(next key, a)`. -/
theorem extend_atFresh {α : Type} {cat : Catalog} (q : Query (Nat × α)) (a : α) :
    cat.eval (extend (atFresh q) (fun _ => a)) = [(freshKey (cat.eval q), a)] := by
  rw [extend_rows, atFresh_rows]
  rfl

theorem count_rows {α : Type} {cat : Catalog} (q : Query α) :
    cat.eval (count q) = [(cat.eval q).length] := by
  simp [Catalog.eval]

theorem singular_rows {α : Type} {cat : Catalog} (q : Query α) :
    cat.eval (singular q) = ([(cat.eval q).length].filter (fun n => n == 1)) := by
  unfold singular
  rw [restrict_rows, count_rows]

theorem pick_rows {α β : Type} {cat : Catalog} (flag : Query β) (yes no : Query α) :
    cat.eval (pick flag yes no) =
      if (cat.eval flag).isEmpty = true then cat.eval no else cat.eval yes := by
  simp [Catalog.eval]

theorem pick_no {α β : Type} {cat : Catalog} (flag : Query β) (yes no : Query α)
    (h : (cat.eval flag).isEmpty = true) :
    cat.eval (pick flag yes no) = cat.eval no := by
  rw [pick_rows, ite_eq_left h]

theorem pick_yes {α β : Type} {cat : Catalog} (flag : Query β) (yes no : Query α)
    (h : ¬ ((cat.eval flag).isEmpty = true)) :
    cat.eval (pick flag yes no) = cat.eval yes := by
  rw [pick_rows, ite_eq_right h]

/-- `project` of one row is that row's image. -/
theorem project_singleton {α β : Type} [BEq β] [LawfulBEq β] {cat : Catalog}
    (q : Query α) (f : α → β) (a : α) (h : cat.eval q = [a]) :
    cat.eval (project q f) = [f a] := by
  rw [project_rows, h]
  exact eraseDups_eq_self (by simp)

/-- `singular` holds exactly when the query is one row. -/
theorem singular_one {α : Type} {cat : Catalog} (q : Query α) (a : α)
    (h : cat.eval q = [a]) : cat.eval (singular q) = [1] := by
  rw [singular_rows, h]
  simp

theorem singular_ne_one {α : Type} {cat : Catalog} (q : Query α)
    (h : (cat.eval q).length ≠ 1) : cat.eval (singular q) = [] := by
  rw [singular_rows]
  have hf : ((cat.eval q).length == 1) = false := (beq_eq_false_iff_ne).mpr h
  simp [hf]

theorem pick_singular_one {α β : Type} {cat : Catalog}
    (flag : Query α) (a : α) (yes no : Query β) (h : cat.eval flag = [a]) :
    cat.eval (pick (singular flag) yes no) = cat.eval yes := by
  refine pick_yes (singular flag) yes no ?_
  rw [singular_one flag a h]
  simp

theorem pick_singular_miss {α β : Type} {cat : Catalog}
    (flag : Query α) (yes no : Query β) (h : (cat.eval flag).length ≠ 1) :
    cat.eval (pick (singular flag) yes no) = cat.eval no := by
  refine pick_no (singular flag) yes no ?_
  rw [singular_ne_one flag h]
  rfl

/-- `join` of two singleton queries, when the predicate holds of that pair. -/
theorem join_singleton {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {cat : Catalog} (q : Query α) (r : Query β) (a : α) (b : β)
    (ok : α → β → Bool) (hq : cat.eval q = [a]) (hr : cat.eval r = [b])
    (hok : ok a b = true) : cat.eval (join q r ok) = [(a, b)] := by
  rw [join_rows, hq, hr]
  have hbody : ([b].filter (ok a)).map (fun y => (a, y)) = [(a, b)] := by
    rw [List.filter_cons_of_pos (p := ok a) hok, List.filter_nil, List.map_cons, List.map_nil]
  simp [hbody]
  exact eraseDups_eq_self (by simp)

/-- `join` of a count with one row. The key is the counted length. -/
theorem join_count_singleton {α β : Type} [BEq β] [LawfulBEq β] {cat : Catalog}
    (q : Query α) (r : Query β) (b : β) (ok : Nat → β → Bool)
    (hr : cat.eval r = [b]) (hok : ok (cat.eval q).length b = true) :
    cat.eval (join (count q) r ok) = [((cat.eval q).length, b)] := by
  exact join_singleton (count q) r (cat.eval q).length b ok (count_rows q) hr hok

/-- An `update` whose predicate matches nothing is the identity. -/
theorem update_id {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (q : Query α) (p : α → Bool) (f : α → α)
    (h : ∀ a ∈ cat.eval q, p a = false) : cat.eval (update q p f) = cat.eval q := by
  rw [update_rows]
  have hmap : (cat.eval q).map (fun b => if p b then f b else b) = cat.eval q := by
    simpa [List.map_id] using
      List.map_congr_left
        (f := fun b => if p b then f b else b) (g := id) (l := cat.eval q) fun a ha => by
        have hnot : ¬ (p a = true) := by
          rw [h a ha]
          exact Bool.false_ne_true
        rw [ite_eq_right hnot]
        rfl
  rw [hmap, eraseDups_eq_self (Catalog.eval_nodup cat q)]

namespace Catalog

private def imageOf (x : Except Web.Persist.Format.FormatError Web.Persist.Format.Image)
    (fallback : Web.Persist.Format.Image) : Web.Persist.Format.Image :=
  match x with
  | .ok found => found
  | .error _ => fallback

/-- Commit `entries` as one rels snapshot. The page file does not affect `read`. -/
@[irreducible] private def persist (entries : List (String × List UInt8)) :
    Web.Persist.Format.Image :=
  imageOf (Web.Persist.Format.commitSnapshot Web.Persist.Format.blank entries)
    Web.Persist.Format.blank

/-- Save the value of `q` under `name` and commit the page file.
The expression is read from this catalog. -/
def write {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α) (name : String)
    (q : Query α) : Catalog :=
  let bytes := (listCodec c).save (cat.eval q)
  let entries := (name, bytes) :: cat.entries.filter fun e => !(e.1 == name)
  { entries, file := persist entries }

/-- Writing `q` and reading that name returns the value of `q`. -/
theorem read_write {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (q : Query α) :
    ((cat.write c name q).read c name).map (·.rows) = some (cat.eval q) := by
  unfold write read
  rw [fetch_head]
  simp [loadExact_save, eraseDups_eq_self (eval_nodup cat q)]

theorem fetch_write {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (q : Query α) :
    fetch (cat.write c name q).entries name = some ((listCodec c).save (cat.eval q)) := by
  unfold write
  exact fetch_head name ((listCodec c).save (cat.eval q)) _

/-- Writing `name` leaves the bytes stored under a different name. -/
theorem fetch_write_ne {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name other : String) (q : Query α) (h : ¬ ((other == name) = true)) :
    fetch (cat.write c name q).entries other = fetch cat.entries other := by
  unfold write
  rw [fetch_skip (not_beq_symm h)]
  exact fetch_filter_ne cat.entries other name h

/-- Writing one relvar does not change the read of another. -/
theorem read_write_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (c : Codec α) (name : String) (c' : Codec β) (other : String)
    (q : Query α) (h : ¬ ((other == name) = true)) :
    (cat.write c name q).read c' other = cat.read c' other := by
  unfold read
  rw [fetch_write_ne cat c name other q h]

theorem read_rows_nodup {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) {rows : List α}
    (h : (cat.read c name).map (·.rows) = some rows) : rows.Nodup := by
  cases hv : cat.read c name with
  | none => simp [hv] at h
  | some v =>
    have hr : v.rows = rows := by simpa [hv] using h
    simpa [hr] using v.nodup

/-- Save `new` under `name` when it differs from `old`. Equal rows stay put. -/
def writeIf {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (old new : List α) : Catalog :=
  if new == old then cat else cat.write c name (ofList new)

theorem writeIf_same {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (old : List α) : writeIf cat c name old old = cat := by
  unfold writeIf
  rw [ite_eq_left (beq_self_eq_true old)]

theorem writeIf_replace {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (old new : List α) (h : ¬ ((new == old) = true)) :
    writeIf cat c name old new = cat.write c name (ofList new) := by
  unfold writeIf
  rw [ite_eq_right h]

theorem read_writeIf {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (old new : List α)
    (hread : (cat.read c name).map (·.rows) = some old) (hnew : new.Nodup) :
    ((writeIf cat c name old new).read c name).map (·.rows) = some new := by
  by_cases h : new = old
  · rw [h, writeIf_same]
    simpa [h] using hread
  · unfold writeIf
    have hfalse : (new == old) = false := (beq_eq_false_iff_ne).mpr h
    have hnot : ¬ ((new == old) = true) := by
      rw [hfalse]
      exact Bool.false_ne_true
    rw [ite_eq_right hnot, read_write cat c name (ofList new), ofList_rows new hnew]

theorem read_writeIf_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (c : Codec α) (name : String) (c' : Codec β) (other : String)
    (old new : List α) (h : ¬ ((other == name) = true)) :
    (writeIf cat c name old new).read c' other = cat.read c' other := by
  unfold writeIf
  split
  · rfl
  · exact read_write_ne cat c name c' other (ofList new) h

/-- Store `base.eval q` under `name` in `cat` when it differs from the rows
`cat` already holds. `base` is the catalog the expression reads. -/
def assignFrom {α : Type} [BEq α] [LawfulBEq α] (base cat : Catalog) (c : Codec α)
    (name : String) (q : Query α) : Catalog :=
  writeIf cat c name (readList cat c name) (base.eval q)

/-- Store the value of `q` when it differs from the rows already under `name`.
The expression is read from this catalog, not by the caller. -/
def assign {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (q : Query α) : Catalog :=
  assignFrom cat cat c name q

theorem assign_same {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (q : Query α) (h : cat.eval q = readList cat c name) :
    assign cat c name q = cat := by
  unfold assign assignFrom
  rw [h, writeIf_same]

theorem readList_write {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (xs : List α) (h : xs.Nodup) :
    readList (cat.write c name (ofList xs)) c name = xs := by
  unfold readList
  rw [fetch_write]
  have hrows : cat.eval (ofList xs) = xs := ofList_rows xs h
  simp [loadExact_save, hrows, eraseDups_eq_self h]

theorem readList_write_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (c : Codec α) (name : String) (c' : Codec β) (other : String)
    (q : Query α) (h : ¬ ((other == name) = true)) :
    readList (cat.write c name q) c' other = readList cat c' other := by
  unfold readList
  rw [fetch_write_ne cat c name other q h]

theorem readList_writeIf {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (old new : List α) (hread : readList cat c name = old)
    (hnew : new.Nodup) :
    readList (writeIf cat c name old new) c name = new := by
  by_cases h : new = old
  · rw [h, writeIf_same, hread]
  · unfold writeIf
    have hfalse : (new == old) = false := (beq_eq_false_iff_ne).mpr h
    have hnot : ¬ ((new == old) = true) := by
      rw [hfalse]
      exact Bool.false_ne_true
    rw [ite_eq_right hnot]
    exact readList_write cat c name new hnew

theorem readList_writeIf_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (c : Codec α) (name : String) (c' : Codec β) (other : String)
    (old new : List α) (h : ¬ ((other == name) = true)) :
    readList (writeIf cat c name old new) c' other = readList cat c' other := by
  unfold writeIf
  split
  · rfl
  · exact readList_write_ne cat c name c' other (ofList new) h

/-- `assignFrom` stores `base.eval q`. A missing relvar whose value is `[]` stays missing
for `read`, and `readList` of that name is still `[]`. -/
theorem readList_assignFrom {α : Type} [BEq α] [LawfulBEq α]
    (base cat : Catalog) (c : Codec α) (name : String) (q : Query α) :
    readList (assignFrom base cat c name q) c name = base.eval q := by
  unfold assignFrom
  exact readList_writeIf cat c name (readList cat c name) (base.eval q) rfl (eval_nodup base q)

theorem readList_assign {α : Type} [BEq α] [LawfulBEq α]
    (cat : Catalog) (c : Codec α) (name : String) (q : Query α) :
    readList (assign cat c name q) c name = cat.eval q := by
  unfold assign
  exact readList_assignFrom cat cat c name q

/-- A relvar that already decodes becomes `some (base.eval q)` after `assignFrom`. -/
theorem read_assignFrom_of_some {α : Type} [BEq α] [LawfulBEq α]
    (base cat : Catalog) (c : Codec α) (name : String) (q : Query α) {rows : List α}
    (h : (cat.read c name).map (·.rows) = some rows) :
    ((assignFrom base cat c name q).read c name).map (·.rows) = some (base.eval q) := by
  have hlist : readList cat c name = rows := readList_of_read cat c name h
  unfold assignFrom
  rw [hlist]
  exact read_writeIf cat c name rows (base.eval q) h (eval_nodup base q)

theorem read_assign_of_some {α : Type} [BEq α] [LawfulBEq α]
    (cat : Catalog) (c : Codec α) (name : String) (q : Query α) {rows : List α}
    (h : (cat.read c name).map (·.rows) = some rows) :
    ((assign cat c name q).read c name).map (·.rows) = some (cat.eval q) := by
  unfold assign
  exact read_assignFrom_of_some cat cat c name q h

/-- `none` rows means the relvar did not decode. -/
theorem read_of_rows_none {α : Type} [BEq α] [LawfulBEq α]
    (cat : Catalog) (c : Codec α) (name : String)
    (h : (cat.read c name).map (·.rows) = none) :
    cat.read c name = none := by
  cases hr : cat.read c name with
  | none => rfl
  | some v => simp [hr] at h

theorem readList_assignFrom_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (base cat : Catalog) (c : Codec α) (name : String) (c' : Codec β) (other : String)
    (q : Query α) (h : ¬ ((other == name) = true)) :
    readList (assignFrom base cat c name q) c' other = readList cat c' other := by
  unfold assignFrom
  exact readList_writeIf_ne cat c name c' other (readList cat c name) (base.eval q) h

theorem readList_assign_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (c : Codec α) (name : String) (c' : Codec β) (other : String)
    (q : Query α) (h : ¬ ((other == name) = true)) :
    readList (assign cat c name q) c' other = readList cat c' other := by
  unfold assign
  exact readList_assignFrom_ne cat cat c name c' other q h

theorem read_assignFrom_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (base cat : Catalog) (c : Codec α) (name : String) (c' : Codec β) (other : String)
    (q : Query α) (h : ¬ ((other == name) = true)) :
    (assignFrom base cat c name q).read c' other = cat.read c' other := by
  unfold assignFrom
  exact read_writeIf_ne cat c name c' other (readList cat c name) (base.eval q) h

theorem read_assign_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (c : Codec α) (name : String) (c' : Codec β) (other : String)
    (q : Query α) (h : ¬ ((other == name) = true)) :
    (assign cat c name q).read c' other = cat.read c' other := by
  unfold assign
  exact read_assignFrom_ne cat cat c name c' other q h

private theorem imageOf_ok (x : Except Web.Persist.Format.FormatError Web.Persist.Format.Image)
    (fallback image : Web.Persist.Format.Image) (h : x = .ok image) :
    imageOf x fallback = image := by
  cases h
  rfl

private theorem read_persist (entries : List (String × List UInt8))
    (h : Web.Persist.Format.SnapshotOk entries) :
    Web.Persist.Format.readSnapshot (persist entries) = .ok entries := by
  refine Exists.elim (Web.Persist.Format.roundtrip.image entries h) ?_
  intro image hpair
  have hcommit := hpair.1
  have hread := hpair.2
  unfold persist
  rw [imageOf_ok (Web.Persist.Format.commitSnapshot Web.Persist.Format.blank entries)
    Web.Persist.Format.blank image hcommit]
  exact hread

/-- `entries` fit in the page file, and `file` is the commit of those bytes. -/
def Filed (cat : Catalog) : Prop :=
  Web.Persist.Format.SnapshotOk cat.entries ∧
    Web.Persist.Format.readSnapshot cat.file = .ok cat.entries

theorem filed_empty : Filed empty := by
  refine ⟨Web.Persist.Format.snapshotOk_nil, ?_⟩
  have hfile : empty.file = Web.Persist.Format.blank := rfl
  rw [hfile]
  exact Web.Persist.Format.readSnapshot_blank

theorem filed_write {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (q : Query α)
    (h : Web.Persist.Format.SnapshotOk (cat.write c name q).entries) :
    Filed (cat.write c name q) := by
  refine ⟨h, ?_⟩
  have hround := read_persist (cat.write c name q).entries h
  unfold write at hround ⊢
  dsimp only at hround ⊢
  exact hround

theorem filed_writeIf {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (old new : List α) (hcat : Filed cat)
    (h : Web.Persist.Format.SnapshotOk (writeIf cat c name old new).entries) :
    Filed (writeIf cat c name old new) := by
  unfold writeIf at h ⊢
  by_cases hsame : (new == old) = true
  · rw [ite_eq_left hsame]
    exact hcat
  · rw [ite_eq_right hsame] at h ⊢
    exact filed_write cat c name (ofList new) h

theorem filed_assignFrom {α : Type} [BEq α] [LawfulBEq α] (base cat : Catalog) (c : Codec α)
    (name : String) (q : Query α) (hcat : Filed cat)
    (h : Web.Persist.Format.SnapshotOk (assignFrom base cat c name q).entries) :
    Filed (assignFrom base cat c name q) := by
  unfold assignFrom
  exact filed_writeIf cat c name (readList cat c name) (base.eval q) hcat h

theorem filed_assign {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (q : Query α) (hcat : Filed cat)
    (h : Web.Persist.Format.SnapshotOk (assign cat c name q).entries) :
    Filed (assign cat c name q) := by
  unfold assign
  exact filed_assignFrom cat cat c name q hcat h

/-- Two assigns. The outer write commits the final entries, or it keeps the inner assign. -/
theorem filed_assign2 {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (c1 : Codec α) (n1 : String) (q1 : Query α)
    (c2 : Codec β) (n2 : String) (q2 : Query β)
    (hcat : Filed cat)
    (hok : Web.Persist.Format.SnapshotOk
      (assign (assign cat c1 n1 q1) c2 n2 q2).entries) :
    Filed (assign (assign cat c1 n1 q1) c2 n2 q2) := by
  have hwrite : assign (assign cat c1 n1 q1) c2 n2 q2 =
      writeIf (assign cat c1 n1 q1) c2 n2
        (readList (assign cat c1 n1 q1) c2 n2)
        ((assign cat c1 n1 q1).eval q2) := rfl
  rw [hwrite] at hok ⊢
  unfold writeIf at hok ⊢
  by_cases hsame :
      ((assign cat c1 n1 q1).eval q2 ==
        readList (assign cat c1 n1 q1) c2 n2) = true
  · rw [ite_eq_left hsame] at hok ⊢
    exact filed_assign cat c1 n1 q1 hcat hok
  · rw [ite_eq_right hsame] at hok ⊢
    exact filed_write (assign cat c1 n1 q1) c2 n2
      (ofList ((assign cat c1 n1 q1).eval q2)) hok

/-- `assignFrom` over one `assign`. The base catalog supplies the stored rows. -/
theorem filed_assignFrom1 {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (base cat : Catalog) (c1 : Codec α) (n1 : String) (q1 : Query α)
    (c2 : Codec β) (n2 : String) (q2 : Query β)
    (hcat : Filed cat)
    (hok : Web.Persist.Format.SnapshotOk
      (assignFrom base (assign cat c1 n1 q1) c2 n2 q2).entries) :
    Filed (assignFrom base (assign cat c1 n1 q1) c2 n2 q2) := by
  have hwrite : assignFrom base (assign cat c1 n1 q1) c2 n2 q2 =
      writeIf (assign cat c1 n1 q1) c2 n2
        (readList (assign cat c1 n1 q1) c2 n2) (base.eval q2) := rfl
  rw [hwrite] at hok ⊢
  unfold writeIf at hok ⊢
  by_cases hsame :
      (base.eval q2 == readList (assign cat c1 n1 q1) c2 n2) = true
  · rw [ite_eq_left hsame] at hok ⊢
    exact filed_assign cat c1 n1 q1 hcat hok
  · rw [ite_eq_right hsame] at hok ⊢
    exact filed_write (assign cat c1 n1 q1) c2 n2 (ofList (base.eval q2)) hok

/-- `assignFrom` over two assigns. The base catalog supplies the stored rows. -/
theorem filed_assignFrom2 {α β γ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    [BEq γ] [LawfulBEq γ]
    (base cat : Catalog) (c0 : Codec α) (n0 : String) (q0 : Query α)
    (c1 : Codec β) (n1 : String) (q1 : Query β)
    (c2 : Codec γ) (n2 : String) (q2 : Query γ)
    (hcat : Filed cat)
    (hok : Web.Persist.Format.SnapshotOk
      (assignFrom base (assign (assign cat c0 n0 q0) c1 n1 q1) c2 n2 q2).entries) :
    Filed (assignFrom base (assign (assign cat c0 n0 q0) c1 n1 q1) c2 n2 q2) := by
  have hwrite : assignFrom base (assign (assign cat c0 n0 q0) c1 n1 q1) c2 n2 q2 =
      writeIf (assign (assign cat c0 n0 q0) c1 n1 q1) c2 n2
        (readList (assign (assign cat c0 n0 q0) c1 n1 q1) c2 n2) (base.eval q2) := rfl
  rw [hwrite] at hok ⊢
  unfold writeIf at hok ⊢
  by_cases hsame :
      (base.eval q2 ==
        readList (assign (assign cat c0 n0 q0) c1 n1 q1) c2 n2) = true
  · rw [ite_eq_left hsame] at hok ⊢
    exact filed_assign2 cat c0 n0 q0 c1 n1 q1 hcat hok
  · rw [ite_eq_right hsame] at hok ⊢
    exact filed_write (assign (assign cat c0 n0 q0) c1 n1 q1) c2 n2
      (ofList (base.eval q2)) hok

/-- Writers the next layer may use. A final `SnapshotOk` is the caller's side condition. -/
structure Store where
  empty : Filed Catalog.empty
  write : ∀ {α : Type} [BEq α] [LawfulBEq α],
    ∀ (cat : Catalog) (c : Codec α) (name : String) (q : Query α),
      Web.Persist.Format.SnapshotOk (Catalog.write cat c name q).entries →
        Filed (Catalog.write cat c name q)
  writeIf : ∀ {α : Type} [BEq α] [LawfulBEq α],
    ∀ (cat : Catalog) (c : Codec α) (name : String) (old new : List α),
      Filed cat →
        Web.Persist.Format.SnapshotOk (Catalog.writeIf cat c name old new).entries →
          Filed (Catalog.writeIf cat c name old new)
  assignFrom : ∀ {α : Type} [BEq α] [LawfulBEq α],
    ∀ (base cat : Catalog) (c : Codec α) (name : String) (q : Query α),
      Filed cat →
        Web.Persist.Format.SnapshotOk (Catalog.assignFrom base cat c name q).entries →
          Filed (Catalog.assignFrom base cat c name q)
  assign : ∀ {α : Type} [BEq α] [LawfulBEq α],
    ∀ (cat : Catalog) (c : Codec α) (name : String) (q : Query α),
      Filed cat →
        Web.Persist.Format.SnapshotOk (Catalog.assign cat c name q).entries →
          Filed (Catalog.assign cat c name q)
  assign2 : ∀ {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β],
    ∀ (cat : Catalog) (c1 : Codec α) (n1 : String) (q1 : Query α)
      (c2 : Codec β) (n2 : String) (q2 : Query β),
      Filed cat →
        Web.Persist.Format.SnapshotOk
          (Catalog.assign (Catalog.assign cat c1 n1 q1) c2 n2 q2).entries →
          Filed (Catalog.assign (Catalog.assign cat c1 n1 q1) c2 n2 q2)
  assignFrom1 : ∀ {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β],
    ∀ (base cat : Catalog) (c1 : Codec α) (n1 : String) (q1 : Query α)
      (c2 : Codec β) (n2 : String) (q2 : Query β),
      Filed cat →
        Web.Persist.Format.SnapshotOk
          (Catalog.assignFrom base (Catalog.assign cat c1 n1 q1) c2 n2 q2).entries →
          Filed (Catalog.assignFrom base (Catalog.assign cat c1 n1 q1) c2 n2 q2)
  assignFrom2 : ∀ {α β γ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
      [BEq γ] [LawfulBEq γ],
    ∀ (base cat : Catalog) (c0 : Codec α) (n0 : String) (q0 : Query α)
      (c1 : Codec β) (n1 : String) (q1 : Query β)
      (c2 : Codec γ) (n2 : String) (q2 : Query γ),
      Filed cat →
        Web.Persist.Format.SnapshotOk
          (Catalog.assignFrom base
            (Catalog.assign (Catalog.assign cat c0 n0 q0) c1 n1 q1) c2 n2 q2).entries →
          Filed (Catalog.assignFrom base
            (Catalog.assign (Catalog.assign cat c0 n0 q0) c1 n1 q1) c2 n2 q2)

/-- `empty`, one writer, and a chain of two writers. -/
theorem store : Store where
  empty := filed_empty
  write := filed_write
  writeIf := filed_writeIf
  assignFrom := filed_assignFrom
  assign := filed_assign
  assign2 := filed_assign2
  assignFrom1 := filed_assignFrom1
  assignFrom2 := filed_assignFrom2

/-- The rows a filed catalog decoded are the rows in its snapshot. -/
theorem filed_rows {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (c : Codec α)
    (name : String) (rows : List α) (hcat : Filed cat)
    (h : (cat.read c name).map (·.rows) = some rows) :
    ∃ records bytes,
      Web.Persist.Format.readSnapshot cat.file = .ok records ∧
      records = cat.entries ∧
      fetch records name = some bytes ∧
      (loadExact (listCodec c) bytes).map (·.eraseDups) = some rows := by
  have hfile : Web.Persist.Format.readSnapshot cat.file = .ok cat.entries := hcat.2
  unfold read at h
  cases hfetch : fetch cat.entries name with
  | none => simp [hfetch] at h
  | some bytes =>
    cases hload : loadExact (listCodec c) bytes with
    | none => simp [hfetch, hload] at h
    | some xs =>
      have hrows : xs.eraseDups = rows := by
        simp [hfetch, hload] at h
        exact h
      refine ⟨cat.entries, bytes, hfile, rfl, hfetch, ?_⟩
      rw [hload]
      unfold Option.map
      rw [hrows]

end Catalog

#guard Catalog.eval Catalog.empty (ofList [1, 1, 2]) == [1, 2]
#guard Catalog.eval Catalog.empty (count (ofList [1, 1, 2])) == [2]
#guard Catalog.eval Catalog.empty (singular (ofList [1])) == [1]
#guard Catalog.eval Catalog.empty (singular (ofList ([] : List Nat))) == []
#guard Catalog.eval Catalog.empty (singular (ofList [1, 2])) == []
#guard Catalog.eval Catalog.empty
  (pick (singular (ofList ([] : List Nat))) (ofList [1]) (ofList [2])) == [2]
#guard Catalog.eval Catalog.empty
  (pick (singular (ofList [7])) (ofList [1]) (ofList [2])) == [1]
#guard ((none : Option Nat) == none) == true
#guard ((none : Option Nat) == some 1) == false
#guard ((some 1 : Option Nat) == some 1) == true
#guard
  let notes := ofList [(1, some "a"), (2, none), (3, some "b")]
  Catalog.eval Catalog.empty (restrict notes (fun p => p.2.isSome)) ==
    [(1, some "a"), (3, some "b")]
#guard Catalog.eval Catalog.empty (union (ofList [1, 2]) (ofList [2, 3])) == [1, 2, 3]
#guard Catalog.eval Catalog.empty (minus (ofList [1, 2, 3]) (ofList [2, 3])) == [1]
#guard Catalog.eval Catalog.empty (intersect (ofList [1, 2, 3]) (ofList [2, 3, 4])) == [2, 3]
#guard Catalog.eval Catalog.empty (project (ofList [("a", 1), ("a", 2), ("b", 1)]) Prod.fst) ==
  ["a", "b"]
#guard Catalog.eval Catalog.empty (extend (ofList ["a", "b"]) some) ==
  [("a", some "a"), ("b", some "b")]
#guard
  let left := ofList [("a", 1), ("b", 2)]
  let right := ofList [("b", true), ("c", false)]
  Catalog.eval Catalog.empty (join left right (fun a b => a.1 == b.1)) ==
    [(("b", 2), ("b", true))]
#guard Catalog.eval Catalog.empty (insert (ofList [1, 2]) 2) == [1, 2]
#guard Catalog.eval Catalog.empty (insert (ofList [1, 2]) 3) == [3, 1, 2]
#guard Catalog.eval Catalog.empty (delete (ofList [1, 2, 3]) (fun n => n == 2)) == [1, 3]
#guard Catalog.eval Catalog.empty (update (ofList [1, 2, 3]) (fun n => n == 2) (fun _ => 9)) ==
  [1, 9, 3]
#guard Catalog.eval Catalog.empty
  (rename (ofList [1, 2]) (fun n => n + 1) (fun _ _ h => Nat.succ.inj h)) == [2, 3]
#guard
  let cat := Catalog.empty.write natCodec "ids" (ofList [1, 1, 2])
  match cat.read natCodec "ids" with
  | some v => v.name == "ids" && v.rows == [1, 2] &&
      Catalog.eval Catalog.empty v.query == [1, 2]
  | none => false
#guard
  let cat := (Catalog.empty.write natCodec "ids" (ofList [1])).write natCodec "ids"
    (ofList [4, 4, 5])
  match cat.read natCodec "ids" with
  | some v => v.rows == [4, 5]
  | none => false
#guard
  let cat := (Catalog.empty.write natCodec "ids" (ofList [1, 2])).write stringCodec "names"
    (ofList ["a"])
  match cat.read natCodec "ids", cat.read stringCodec "names" with
  | some ids, some names => ids.rows == [1, 2] && names.rows == ["a"]
  | _, _ => false
#guard
  let cat := Catalog.empty.write stringCodec "notes" (ofList ["buy milk"])
  let wal := cat.file.wal
  wal.size ≥ 8 &&
      wal.get! 0 == 0x52 && wal.get! 1 == 0x45 && wal.get! 2 == 0x4C &&
      wal.get! 3 == 0x53 && wal.get! 4 == 0x57 && wal.get! 5 == 0x41 &&
      wal.get! 6 == 0x4C && wal.get! 7 == 0x01 &&
    match Web.Persist.Format.readSnapshot cat.file with
    | .ok records => records == [("notes", (listCodec stringCodec).save ["buy milk"])]
    | _ => false

end Rel

end Web
