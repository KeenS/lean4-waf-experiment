/-
Create, read, update, and delete for a keyed collection.

An application declares a `Relvar` and builds the four queries.

* `create` appends one payload. The key is one past every key still stored.
* `read` keeps the row at one key.
* `setAt` replaces the payload at one key. The key stays.
* `update` rewrites the rows a predicate selects. The application proves the key stays.
* `delete` drops one key.
* `whenOne` runs a child query only when that key is a single row.
* `whenSingle` runs a query only when a restriction is a single row.
A stored row stays in `create`. It stays in `delete` of a different key.
A key that is absent is an empty `read` and an unchanged `delete`.
`payload` of one row is that row.

Assigning one relvar leaves every other name alone. A live relvar denotes the
same rows as the closed `ofList` of what it stores. An application supplies
the predicate, the key fact, and the inequalities of its names.
-/

import Web.Persist.Index

namespace Web.Crud

open Web.Rel

/-- A named collection. `lookup` is `none` when the bytes do not decode.
`rows` is empty in that case. -/
structure Relvar (α : Type) where
  name : String
  codec : Codec α

/-- The live relvar. -/
abbrev Relvar.query {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) : Query α :=
  relvar v.name v.codec

/-- Rows under the name. A missing or undecodable relvar is `[]`. -/
abbrev Relvar.rows {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) (cat : Catalog) :
    List α :=
  Catalog.readList cat v.codec v.name

/-- The stored rows when the bytes decode. -/
abbrev Relvar.lookup {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) (cat : Catalog) :
    Option (List α) :=
  (Catalog.read cat v.codec v.name).map (·.rows)

/-- Write `q` over this relvar. `q` is read from `cat`. -/
abbrev Relvar.assign {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) (cat : Catalog)
    (q : Query α) : Catalog :=
  Catalog.assign cat v.codec v.name q

/-- Write `base.eval q` over this relvar in `cat`. -/
abbrev Relvar.assignFrom {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α)
    (base cat : Catalog) (q : Query α) : Catalog :=
  Catalog.assignFrom base cat v.codec v.name q

theorem Relvar.query_rows {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) (cat : Catalog) :
    cat.eval v.query = v.rows cat := by
  unfold Relvar.query Relvar.rows
  exact relvar_rows v.name v.codec

theorem Relvar.query_lookup {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) (cat : Catalog)
    (rows : List α) (h : v.lookup cat = some rows) : cat.eval v.query = rows := by
  unfold Relvar.query
  rw [relvar_rows]
  exact Catalog.readList_of_read cat v.codec v.name h

theorem Relvar.rows_nodup {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) (cat : Catalog) :
    (v.rows cat).Nodup :=
  Catalog.readList_nodup cat v.codec v.name

theorem Relvar.lookup_nodup {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) (cat : Catalog)
    (rows : List α) (h : v.lookup cat = some rows) : rows.Nodup := by
  rw [← Catalog.readList_of_read cat v.codec v.name h]
  exact Relvar.rows_nodup v cat

theorem Relvar.rows_assign {α : Type} [BEq α] [LawfulBEq α] (v : Relvar α) (cat : Catalog)
    (q : Query α) : v.rows (v.assign cat q) = cat.eval q :=
  Catalog.readList_assign cat v.codec v.name q

/-- Writing `v` leaves `w` unchanged when the names differ. -/
theorem Relvar.rows_assign_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (v : Relvar α) (w : Relvar β) (cat : Catalog) (q : Query α)
    (h : ¬ ((w.name == v.name) = true)) : w.rows (v.assign cat q) = w.rows cat :=
  Catalog.readList_assign_ne cat v.codec v.name w.codec w.name q h

theorem Relvar.lookup_assign_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (v : Relvar α) (w : Relvar β) (cat : Catalog) (q : Query α)
    (h : ¬ ((w.name == v.name) = true)) : w.lookup (v.assign cat q) = w.lookup cat := by
  unfold Relvar.lookup Relvar.assign
  rw [Catalog.read_assign_ne cat v.codec v.name w.codec w.name q h]

theorem Relvar.rows_assignFrom_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (v : Relvar α) (w : Relvar β) (base cat : Catalog) (q : Query α)
    (h : ¬ ((w.name == v.name) = true)) :
    w.rows (v.assignFrom base cat q) = w.rows cat :=
  Catalog.readList_assignFrom_ne base cat v.codec v.name w.codec w.name q h

theorem Relvar.lookup_assignFrom_ne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (v : Relvar α) (w : Relvar β) (base cat : Catalog) (q : Query α)
    (h : ¬ ((w.name == v.name) = true)) :
    w.lookup (v.assignFrom base cat q) = w.lookup cat := by
  unfold Relvar.lookup Relvar.assignFrom
  rw [Catalog.read_assignFrom_ne base cat v.codec v.name w.codec w.name q h]

/-- Append one payload. The key is one past every key `q` still denotes. -/
abbrev create {α : Type} [BEq α] [LawfulBEq α] (q : Query (Nat × α)) (a : α) :
    Query (Nat × α) :=
  union q (extend (atFresh q) (fun _ => a))

/-- The rows whose key is `i`. -/
abbrev read {α : Type} (q : Query (Nat × α)) (i : Nat) : Query (Nat × α) :=
  restrict q (fun p => p.1 == i)

/-- Rewrite every row `pred` accepts. The application proves `(f a).1 = a.1`. -/
abbrev update {α : Type} [BEq α] [LawfulBEq α] (q : Query (Nat × α))
    (pred : Nat × α → Bool) (f : Nat × α → Nat × α) : Query (Nat × α) :=
  Web.Rel.update q pred f

/-- Drop every row whose key is `i`. -/
abbrev delete {α : Type} (q : Query (Nat × α)) (i : Nat) : Query (Nat × α) :=
  Web.Rel.delete q (fun p => p.1 == i)

/-- Replace the payload at key `i`. The key stays. -/
abbrev setAt {α : Type} [BEq α] [LawfulBEq α] (q : Query (Nat × α)) (i : Nat) (f : α → α) :
    Query (Nat × α) :=
  update q (fun p => p.1 == i) (fun p => (p.1, f p.2))

/-- Run `yes` only when `q` restricted by `pred` is one row. Otherwise run `no`. -/
abbrev whenSingle {α β : Type} (q : Query α) (pred : α → Bool) (yes no : Query β) : Query β :=
  pick (singular (restrict q pred)) yes no

/-- Run `yes` only when key `i` is one row of `parent`. Otherwise run `no`. -/
abbrev whenOne {α β : Type} (parent : Query (Nat × α)) (i : Nat) (yes no : Query β) :
    Query β :=
  whenSingle parent (fun p => p.1 == i) yes no

/-- The payload of a one-row read. Any other shape is `none`. -/
def payload {α : Type} : List (Nat × α) → Option α
  | [(_, a)] => some a
  | _ => none

/-- `payload` returns `some a` only for a one-row list whose payload is `a`. -/
theorem payload_singleton {α : Type} (xs : List (Nat × α)) (a : α)
    (h : payload xs = some a) : ∃ k, xs = [(k, a)] := by
  match xs with
  | [] => simp [payload] at h
  | [p] =>
    cases p with
    | mk k tk =>
      simp [payload] at h
      exact ⟨k, by simp [h]⟩
  | _ :: _ :: _ => simp [payload] at h

theorem create_keyed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : keyed rows) (a : α) :
    Catalog.eval Catalog.empty (create (ofList rows) a) =
      rows ++ [(freshKey rows, a)] := by
  have hrow := extend_atFresh (cat := Catalog.empty) (ofList rows) a
  rw [ofList_rows rows (keyed_nodup rows h)] at hrow
  exact union_keyed_row rows h _ _ hrow

theorem create_indexed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (a : α) :
    Catalog.eval Catalog.empty (create (ofList rows) a) =
      rows ++ [(rows.length, a)] := by
  have hrow := extend_atFresh (cat := Catalog.empty) (ofList rows) a
  rw [ofList_rows rows (indexed_nodup rows h), freshKey_indexed rows h] at hrow
  exact union_indexed_row rows h _ _ hrow

theorem create_keyed_keeps {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : keyed rows) (a : α) :
    keyed (Catalog.eval Catalog.empty (create (ofList rows) a)) := by
  rw [create_keyed rows h a]
  exact keyed_append_fresh rows h a

theorem create_indexed_keeps {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (a : α) :
    indexed (Catalog.eval Catalog.empty (create (ofList rows) a)) := by
  rw [create_indexed rows h a]
  exact indexed_append rows h a

/-- A row already stored stays after `create`. -/
theorem mem_create {α : Type} [BEq α] [LawfulBEq α]
    (rows : List (Nat × α)) (h : keyed rows) (a : α) {p : Nat × α}
    (hp : p ∈ rows) :
    p ∈ Catalog.eval Catalog.empty (create (ofList rows) a) := by
  rw [create_keyed rows h a]
  exact List.mem_append_left _ hp

/-- A payload property at `i` stays after `create`. -/
theorem atKey_create {α : Type} [BEq α] [LawfulBEq α] (i : Nat) (P : α → Prop)
    (rows : List (Nat × α)) (h : keyed rows) (a : α)
    (hp : ∃ b, (i, b) ∈ rows ∧ P b) :
    ∃ b, (i, b) ∈ Catalog.eval Catalog.empty (create (ofList rows) a) ∧ P b := by
  rw [create_keyed rows h a]
  exact atKey_append i P rows (freshKey rows, a) hp

theorem read_indexed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) :
    Catalog.eval Catalog.empty (read (ofList rows) i) =
      if hi : i < rows.length then [rows[i]] else [] :=
  restrict_index rows h i

theorem read_keyed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : keyed rows) (i : Nat) (a : α) (hm : (i, a) ∈ rows) :
    Catalog.eval Catalog.empty (read (ofList rows) i) = [(i, a)] := by
  rw [restrict_rows, ofList_rows rows (keyed_nodup rows h), keyed_filter_key rows h i a hm]

/-- Membership in `read` is a stored row whose key is `i`. -/
theorem mem_read_iff {α : Type} [BEq α] [LawfulBEq α]
    (rows : List (Nat × α)) (hnd : rows.Nodup) (i : Nat) (p : Nat × α) :
    p ∈ Catalog.eval Catalog.empty (read (ofList rows) i) ↔
      p ∈ rows ∧ (p.1 == i) = true := by
  rw [restrict_rows, ofList_rows rows hnd, List.mem_filter]

/-- No stored key `i` means `read` is empty. -/
theorem read_key_miss {α : Type} [BEq α] [LawfulBEq α]
    (rows : List (Nat × α)) (hnd : rows.Nodup) (i : Nat)
    (hmiss : ∀ p, p ∈ rows → p.1 ≠ i) :
    Catalog.eval Catalog.empty (read (ofList rows) i) = [] := by
  rw [restrict_rows, ofList_rows rows hnd, List.filter_eq_nil_iff]
  intro p hp
  rw [beq_iff_eq]
  intro heq
  exact hmiss p hp heq

theorem payload_indexed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) :
    payload (Catalog.eval Catalog.empty (read (ofList rows) i)) =
      if hi : i < rows.length then some rows[i].2 else none := by
  rw [read_indexed rows h i]
  by_cases hi : i < rows.length
  · rw [dite_eq_left hi, indexed_get rows h i hi]
    have hright :
        (if h : i < rows.length then some rows[i].2 else none) = some rows[i].2 := by
      rw [dite_eq_left hi]
    rw [hright]
    unfold payload
    rfl
  · rw [dite_eq_right hi]
    have hright :
        (if h : i < rows.length then some rows[i].2 else none) = none := by
      rw [dite_eq_right hi]
    rw [hright]
    unfold payload
    rfl

theorem payload_keyed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : keyed rows) (i : Nat) (a : α) (hm : (i, a) ∈ rows) :
    payload (Catalog.eval Catalog.empty (read (ofList rows) i)) = some a := by
  rw [read_keyed rows h i a hm]
  unfold payload
  rfl

theorem singular_hit {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (hi : i < rows.length) :
    Catalog.eval Catalog.empty (singular (read (ofList rows) i)) = [1] :=
  singular_index_hit rows h i hi

theorem singular_miss {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (hi : ¬ i < rows.length) :
    Catalog.eval Catalog.empty (singular (read (ofList rows) i)) = [] :=
  singular_index_miss rows h i hi

/-- A key that is not stored is not one row. -/
theorem singular_key_miss {α : Type} [BEq α] [LawfulBEq α]
    (rows : List (Nat × α)) (hnd : rows.Nodup) (i : Nat)
    (hmiss : ∀ p, p ∈ rows → p.1 ≠ i) :
    Catalog.eval Catalog.empty (singular (read (ofList rows) i)) = [] := by
  refine singular_ne_one (read (ofList rows) i) ?_
  rw [read_key_miss rows hnd i hmiss]
  simp

theorem one_present {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (hi : i < rows.length) :
    ¬ ((Catalog.eval Catalog.empty (singular (read (ofList rows) i))).isEmpty = true) := by
  rw [singular_hit rows h i hi]
  decide

theorem one_absent {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (hi : ¬ i < rows.length) :
    (Catalog.eval Catalog.empty (singular (read (ofList rows) i))).isEmpty = true := by
  rw [singular_miss rows h i hi]
  rfl

/-- A key-preserving update of an indexed list is that map. `eraseDups` drops out. -/
theorem update_indexed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (pred : Nat × α → Bool) (f : Nat × α → Nat × α)
    (hf : ∀ a, (f a).1 = a.1) :
    Catalog.eval Catalog.empty (update (ofList rows) pred f) =
      rows.map (fun b => if pred b then f b else b) :=
  Web.Rel.update_indexed rows h pred f hf

theorem update_keyed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : keyed rows) (pred : Nat × α → Bool) (f : Nat × α → Nat × α)
    (hf : ∀ a, (f a).1 = a.1) :
    Catalog.eval Catalog.empty (update (ofList rows) pred f) =
      rows.map (fun b => if pred b then f b else b) :=
  Web.Rel.update_keyed rows h pred f hf

theorem setAt_indexed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (f : α → α) :
    Catalog.eval Catalog.empty (setAt (ofList rows) i f) =
      rows.map (fun b => if b.1 == i then (b.1, f b.2) else b) :=
  update_indexed rows h (fun p => p.1 == i) (fun p => (p.1, f p.2)) (fun _ => rfl)

theorem setAt_keyed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : keyed rows) (i : Nat) (f : α → α) :
    Catalog.eval Catalog.empty (setAt (ofList rows) i f) =
      rows.map (fun b => if b.1 == i then (b.1, f b.2) else b) :=
  update_keyed rows h (fun p => p.1 == i) (fun p => (p.1, f p.2)) (fun _ => rfl)

/-- An update that misses every row stores the same list. -/
theorem update_id_of_false {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (hnd : rows.Nodup) (pred : Nat × α → Bool) (f : Nat × α → Nat × α)
    (hoff : ∀ b, b ∈ rows → pred b = false) :
    Catalog.eval Catalog.empty (update (ofList rows) pred f) = rows := by
  rw [update_rows, ofList_rows rows hnd, map_ite_id rows pred f hoff]
  exact eraseDups_eq_self hnd

/-- A second update stores the first when the predicate is false on that result. -/
theorem update_idem {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (pred : Nat × α → Bool) (f : Nat × α → Nat × α)
    (hoff : ∀ p, p ∈ Catalog.eval Catalog.empty (update (ofList rows) pred f) →
      pred p = false) :
    Catalog.eval Catalog.empty
        (update (ofList (Catalog.eval Catalog.empty (update (ofList rows) pred f))) pred f) =
      Catalog.eval Catalog.empty (update (ofList rows) pred f) :=
  update_id_of_false
    (Catalog.eval Catalog.empty (update (ofList rows) pred f))
    (Catalog.eval_nodup Catalog.empty (update (ofList rows) pred f)) pred f hoff

theorem delete_filter {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : keyed rows) (i : Nat) :
    Catalog.eval Catalog.empty (delete (ofList rows) i) =
      rows.filter (fun p => !(p.1 == i)) := by
  rw [delete_rows, ofList_rows rows (keyed_nodup rows h)]

/-- A row with a different key stays after `delete`. -/
theorem mem_delete_ne {α : Type} [BEq α] [LawfulBEq α]
    (rows : List (Nat × α)) (h : keyed rows) (j : Nat) {p : Nat × α}
    (hp : p ∈ rows) (hne : p.1 ≠ j) :
    p ∈ Catalog.eval Catalog.empty (delete (ofList rows) j) := by
  rw [delete_filter rows h j, List.mem_filter]
  refine ⟨hp, ?_⟩
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  exact hne

/-- A payload property at `i` stays after deleting a different key. -/
theorem atKey_delete {α : Type} [BEq α] [LawfulBEq α] (i j : Nat) (P : α → Prop)
    (rows : List (Nat × α)) (h : keyed rows) (hne : i ≠ j)
    (hp : ∃ b, (i, b) ∈ rows ∧ P b) :
    ∃ b, (i, b) ∈ Catalog.eval Catalog.empty (delete (ofList rows) j) ∧ P b := by
  rw [delete_filter rows h j]
  exact atKey_filter_ne i j P rows hne hp

theorem delete_keeps_keyed {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : keyed rows) (i : Nat) :
    keyed (Catalog.eval Catalog.empty (delete (ofList rows) i)) := by
  rw [delete_filter rows h i]
  exact keyed_filter rows h _

theorem delete_miss {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (hle : rows.length ≤ i) :
    Catalog.eval Catalog.empty (delete (ofList rows) i) = rows := by
  rw [delete_filter rows (indexed_keyed rows h) i, List.filter_eq_self]
  intro p hp
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro heq
  have hlt : p.1 < rows.length := indexed_mem_fst rows h hp
  rw [heq] at hlt
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle)

/-- Deleting a key that is not stored leaves the rows. -/
theorem delete_key_miss {α : Type} [BEq α] [LawfulBEq α]
    (rows : List (Nat × α)) (hnd : rows.Nodup) (i : Nat)
    (hmiss : ∀ p, p ∈ rows → p.1 ≠ i) :
    Catalog.eval Catalog.empty (delete (ofList rows) i) = rows := by
  rw [delete_rows, ofList_rows rows hnd, List.filter_eq_self]
  intro p hp
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  exact hmiss p hp

/-- `delete` drops every row whose key is `i`. -/
theorem delete_fst_ne {α : Type} [BEq α] [LawfulBEq α]
    (rows : List (Nat × α)) (hnd : rows.Nodup) (i : Nat) {p : Nat × α}
    (hp : p ∈ Catalog.eval Catalog.empty (delete (ofList rows) i)) : p.1 ≠ i := by
  rw [delete_rows, ofList_rows rows hnd, List.mem_filter] at hp
  have hnot := hp.2
  rw [Bool.not_eq_true', beq_eq_false_iff_ne] at hnot
  exact hnot

theorem delete_hit {α : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (hi : i < rows.length) :
    Catalog.eval Catalog.empty (delete (ofList rows) i) = rows.eraseIdx i := by
  rw [delete_rows, ofList_rows rows (indexed_nodup rows h)]
  have hrm := removed_rows rows h i
  rw [ite_eq_left hi] at hrm
  exact hrm

theorem whenOne_hit {α β : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (hi : i < rows.length) (yes no : Query β) :
    Catalog.eval Catalog.empty (whenOne (ofList rows) i yes no) =
      Catalog.eval Catalog.empty yes :=
  pick_index_hit rows h i hi yes no

theorem whenOne_miss {α β : Type} [BEq α] [LawfulBEq α] (rows : List (Nat × α))
    (h : indexed rows) (i : Nat) (hi : ¬ i < rows.length) (yes no : Query β) :
    Catalog.eval Catalog.empty (whenOne (ofList rows) i yes no) =
      Catalog.eval Catalog.empty no :=
  pick_index_miss rows h i hi yes no

theorem whenOne_miss_list {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (rows : List (Nat × α)) (h : indexed rows) (i : Nat) (hi : ¬ i < rows.length)
    (yes : Query β) (child : List β) (hnd : child.Nodup) :
    Catalog.eval Catalog.empty (whenOne (ofList rows) i yes (ofList child)) = child := by
  rw [whenOne_miss rows h i hi yes (ofList child), ofList_rows child hnd]

/-- A missing row is inserted at the front. -/
theorem insert_front {α : Type} [BEq α] [LawfulBEq α] (rows : List α) (hnd : rows.Nodup)
    (x : α) (hfresh : x ∉ rows) :
    Catalog.eval Catalog.empty (Web.Rel.insert (ofList rows) x) = x :: rows := by
  rw [insert_fresh (ofList rows) x (by rw [ofList_rows rows hnd]; exact hfresh),
    ofList_rows rows hnd]

/-- Inserting under a present key puts the row at the front when it is new. -/
theorem whenOne_insert_fresh {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (parent : List (Nat × α)) (hk : keyed parent) (i : Nat) (a : α)
    (hm : (i, a) ∈ parent) (child : List β) (hnd : child.Nodup) (x : β)
    (hfresh : x ∉ child) :
    Catalog.eval Catalog.empty
        (whenOne (ofList parent) i (Web.Rel.insert (ofList child) x) (ofList child)) =
      x :: child := by
  have hone := read_keyed parent hk i a hm
  have hsing := singular_one (read (ofList parent) i) (i, a) hone
  have hflag :
      ¬ ((Catalog.eval Catalog.empty (singular (read (ofList parent) i))).isEmpty =
        true) := by
    rw [hsing]
    decide
  rw [pick_yes (singular (read (ofList parent) i)) (Web.Rel.insert (ofList child) x)
      (ofList child) hflag,
    insert_front child hnd x hfresh]

/-- A gated insert keeps a child row that is already stored. -/
theorem whenOne_insert_keeps {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (parent : List (Nat × α)) (child : List β) (i : Nat) (x y : β) (hnd : child.Nodup)
    (hm : y ∈ child) :
    y ∈ Catalog.eval Catalog.empty
      (whenOne (ofList parent) i (Web.Rel.insert (ofList child) x) (ofList child)) := by
  by_cases hempty :
      (Catalog.eval Catalog.empty (singular (read (ofList parent) i))).isEmpty = true
  · rw [pick_no (singular (read (ofList parent) i)) (Web.Rel.insert (ofList child) x)
        (ofList child) hempty, ofList_rows child hnd]
    exact hm
  · rw [pick_yes (singular (read (ofList parent) i)) (Web.Rel.insert (ofList child) x)
        (ofList child) hempty]
    by_cases hseen : x ∈ child
    · rw [insert_seen (ofList child) x (by rw [ofList_rows child hnd]; exact hseen),
        ofList_rows child hnd]
      exact hm
    · rw [insert_fresh (ofList child) x (by rw [ofList_rows child hnd]; exact hseen),
        ofList_rows child hnd]
      exact List.mem_cons_of_mem x hm

/-- A gated delete keeps a row the predicate rejects. A missing parent keeps every row. -/
theorem whenOne_delete_keeps {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (parent : List (Nat × α)) (child : List β) (i : Nat) (pred : β → Bool) (y : β)
    (hnd : child.Nodup) (hreject : pred y = false) (hm : y ∈ child) :
    y ∈ Catalog.eval Catalog.empty
      (whenOne (ofList parent) i (Web.Rel.delete (ofList child) pred) (ofList child)) := by
  by_cases hempty :
      (Catalog.eval Catalog.empty (singular (read (ofList parent) i))).isEmpty = true
  · rw [pick_no (singular (read (ofList parent) i)) (Web.Rel.delete (ofList child) pred)
        (ofList child) hempty, ofList_rows child hnd]
    exact hm
  · rw [pick_yes (singular (read (ofList parent) i)) (Web.Rel.delete (ofList child) pred)
        (ofList child) hempty, delete_rows, ofList_rows child hnd, List.mem_filter]
    refine ⟨hm, ?_⟩
    rw [hreject]
    rfl

/-- Deleting one key keeps a child row of a different key. -/
theorem whenOne_deleteKey_keeps {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (parent : List (Nat × α)) (child : List (Nat × β)) (drop kept : Nat) (a : β)
    (hnd : child.Nodup) (hne : drop ≠ kept) (hm : (kept, a) ∈ child) :
    (kept, a) ∈ Catalog.eval Catalog.empty
      (whenOne (ofList parent) drop (delete (ofList child) drop) (ofList child)) := by
  have hreject : ((fun p : Nat × β => p.1 == drop) (kept, a)) = false :=
    (beq_eq_false_iff_ne).mpr (Ne.symm hne)
  exact whenOne_delete_keeps parent child drop (fun p => p.1 == drop) (kept, a)
    hnd hreject hm

/-- A live `create` denotes the closed `create` of the stored rows. -/
theorem create_bridge {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog)
    (q : Query (Nat × α)) (rows : List (Nat × α)) (a : α) (h : cat.eval q = rows)
    (hnd : rows.Nodup) :
    cat.eval (create q a) =
      Catalog.eval Catalog.empty (create (ofList rows) a) := by
  simp [union_rows, extend_rows, atFresh_rows, h, ofList_rows rows hnd]

theorem read_bridge {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog)
    (q : Query (Nat × α)) (rows : List (Nat × α)) (i : Nat) (h : cat.eval q = rows)
    (hnd : rows.Nodup) :
    cat.eval (read q i) = Catalog.eval Catalog.empty (read (ofList rows) i) := by
  simp [restrict_rows, h, ofList_rows rows hnd]

theorem update_bridge {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog)
    (q : Query (Nat × α)) (rows : List (Nat × α)) (pred : Nat × α → Bool)
    (f : Nat × α → Nat × α) (h : cat.eval q = rows) (hnd : rows.Nodup) :
    cat.eval (update q pred f) =
      Catalog.eval Catalog.empty (update (ofList rows) pred f) := by
  simp [update_rows, h, ofList_rows rows hnd]

theorem deleteIf_bridge {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (q : Query α)
    (rows : List α) (pred : α → Bool) (h : cat.eval q = rows) (hnd : rows.Nodup) :
    cat.eval (Web.Rel.delete q pred) =
      Catalog.eval Catalog.empty (Web.Rel.delete (ofList rows) pred) := by
  simp [delete_rows, h, ofList_rows rows hnd]

theorem delete_bridge {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog)
    (q : Query (Nat × α)) (rows : List (Nat × α)) (i : Nat) (h : cat.eval q = rows)
    (hnd : rows.Nodup) :
    cat.eval (delete q i) = Catalog.eval Catalog.empty (delete (ofList rows) i) :=
  deleteIf_bridge cat q rows (fun p => p.1 == i) h hnd

theorem insert_bridge {α : Type} [BEq α] [LawfulBEq α] (cat : Catalog) (q : Query α)
    (rows : List α) (x : α) (h : cat.eval q = rows) (hnd : rows.Nodup) :
    cat.eval (Web.Rel.insert q x) =
      Catalog.eval Catalog.empty (Web.Rel.insert (ofList rows) x) := by
  simp [insert_rows, h, ofList_rows rows hnd]

theorem whenOne_delete_bridge {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (parent : Query (Nat × α)) (rows : List (Nat × α))
    (child : Query (Nat × β)) (childRows : List (Nat × β)) (i : Nat)
    (hp : cat.eval parent = rows) (hpr : rows.Nodup) (hc : cat.eval child = childRows)
    (hcr : childRows.Nodup) :
    cat.eval (whenOne parent i (delete child i) child) =
      Catalog.eval Catalog.empty
        (whenOne (ofList rows) i (delete (ofList childRows) i) (ofList childRows)) := by
  simp [pick_rows, singular_rows, restrict_rows, delete_rows, hp, hc,
    ofList_rows rows hpr, ofList_rows childRows hcr]

theorem whenOne_insert_bridge {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (parent : Query (Nat × α)) (rows : List (Nat × α))
    (child : Query β) (childRows : List β) (i : Nat) (x : β) (hp : cat.eval parent = rows)
    (hpr : rows.Nodup) (hc : cat.eval child = childRows) (hcr : childRows.Nodup) :
    cat.eval (whenOne parent i (Web.Rel.insert child x) child) =
      Catalog.eval Catalog.empty
        (whenOne (ofList rows) i (Web.Rel.insert (ofList childRows) x)
          (ofList childRows)) := by
  simp [pick_rows, singular_rows, restrict_rows, insert_rows, hp, hc,
    ofList_rows rows hpr, ofList_rows childRows hcr]

theorem whenOne_deleteIf_bridge {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (cat : Catalog) (parent : Query (Nat × α)) (rows : List (Nat × α))
    (child : Query β) (childRows : List β) (i : Nat) (pred : β → Bool)
    (hp : cat.eval parent = rows) (hpr : rows.Nodup) (hc : cat.eval child = childRows)
    (hcr : childRows.Nodup) :
    cat.eval (whenOne parent i (Web.Rel.delete child pred) child) =
      Catalog.eval Catalog.empty
        (whenOne (ofList rows) i (Web.Rel.delete (ofList childRows) pred)
          (ofList childRows)) := by
  simp [pick_rows, singular_rows, restrict_rows, delete_rows, hp, hc,
    ofList_rows rows hpr, ofList_rows childRows hcr]

/-- Assigning `create` stores the old rows plus one fresh key. -/
theorem Relvar.lookup_create {α : Type} [BEq α] [LawfulBEq α] (v : Relvar (Nat × α))
    (cat : Catalog) (rows : List (Nat × α)) (h : v.lookup cat = some rows)
    (hk : keyed rows) (a : α) :
    v.lookup (v.assign cat (create v.query a)) = some (rows ++ [(freshKey rows, a)]) := by
  unfold Relvar.lookup Relvar.assign
  rw [Catalog.read_assign_of_some cat v.codec v.name (create v.query a) h,
    create_bridge cat v.query rows a (Relvar.query_lookup v cat rows h) (keyed_nodup rows hk),
    create_keyed rows hk a]

/-- Assigning a key-preserving `update` stores that map. -/
theorem Relvar.lookup_update {α : Type} [BEq α] [LawfulBEq α] (v : Relvar (Nat × α))
    (cat : Catalog) (rows : List (Nat × α)) (h : v.lookup cat = some rows)
    (hk : keyed rows) (pred : Nat × α → Bool) (f : Nat × α → Nat × α)
    (hf : ∀ a, (f a).1 = a.1) :
    v.lookup (v.assign cat (update v.query pred f)) =
      some (rows.map (fun b => if pred b then f b else b)) := by
  unfold Relvar.lookup Relvar.assign
  rw [Catalog.read_assign_of_some cat v.codec v.name (update v.query pred f) h,
    update_bridge cat v.query rows pred f (Relvar.query_lookup v cat rows h)
      (keyed_nodup rows hk),
    update_keyed rows hk pred f hf]

/-- Assigning `delete` drops that key and keeps every other key. -/
theorem Relvar.lookup_delete {α : Type} [BEq α] [LawfulBEq α] (v : Relvar (Nat × α))
    (cat : Catalog) (rows : List (Nat × α)) (h : v.lookup cat = some rows)
    (hk : keyed rows) (i : Nat) :
    v.lookup (v.assign cat (delete v.query i)) =
      some (rows.filter (fun p => !(p.1 == i))) := by
  unfold Relvar.lookup Relvar.assign
  rw [Catalog.read_assign_of_some cat v.codec v.name (delete v.query i) h,
    delete_bridge cat v.query rows i (Relvar.query_lookup v cat rows h) (keyed_nodup rows hk),
    delete_filter rows hk i]

end Crud

end Web
