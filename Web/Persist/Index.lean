/-
Dense indexes and the row equations that use them.

A list of `(Nat × α)` is indexed when its keys are `s, s + 1, …` in order.
Restricting an indexed list to one key yields that row, or nothing.
A property of the payload at one key survives append, a map that fixes that
row, and a filter that drops a different key. `Prod.snd` commutes with
`eraseIdx`. A conditional map that never takes its branch is the list.
-/

import Web.Persist.Rel

namespace Web

namespace Rel

def indexedFrom {α : Type} (s : Nat) (rows : List (Nat × α)) : Prop :=
  rows.map Prod.fst = List.range' s rows.length

/-- Indexes of `rows` are `0 .. rows.length - 1` in order. -/
def indexed {α : Type} (rows : List (Nat × α)) : Prop :=
  indexedFrom 0 rows

theorem indexedFrom_cons {α : Type} {s : Nat} {p : Nat × α} {rows : List (Nat × α)} :
    indexedFrom s (p :: rows) ↔ p.1 = s ∧ indexedFrom (s + 1) rows := by
  simp [indexedFrom, List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq]

theorem indexed_iff {α : Type} (rows : List (Nat × α)) :
    indexed rows ↔ rows.map Prod.fst = List.range rows.length := by
  simp [indexed, indexedFrom, List.range_eq_range']

theorem indexed_nil {α : Type} : indexed ([] : List (Nat × α)) := by
  simp [indexed, indexedFrom]

theorem indexed_nodup {α : Type} (rows : List (Nat × α)) (h : indexed rows) : rows.Nodup := by
  have hmap : (rows.map Prod.fst).Nodup := by
    rw [(indexed_iff rows).mp h]
    exact List.nodup_range
  exact List.Pairwise.of_map Prod.fst
    (fun a b (hne : a.1 ≠ b.1) => fun heq => hne (congrArg Prod.fst heq)) hmap

theorem indexed_get {α : Type} (rows : List (Nat × α)) (h : indexed rows) (i : Nat)
    (hi : i < rows.length) : rows[i] = (i, rows[i].2) := by
  have hmap := (indexed_iff rows).mp h
  have hopt : (rows.map Prod.fst)[i]? = (List.range rows.length)[i]? :=
    congrArg (fun xs => xs[i]?) hmap
  have hleft : (rows.map Prod.fst)[i]? = some rows[i].1 := by
    simp [hi]
  have hright : (List.range rows.length)[i]? = some i := by
    simp [hi]
  have someEq : some rows[i].1 = some i := by
    rw [← hleft, hopt, hright]
  exact Prod.ext (Option.some.inj someEq) rfl

theorem indexed_mem_fst {α : Type} (rows : List (Nat × α)) (h : indexed rows) {p : Nat × α}
    (hp : p ∈ rows) : p.1 < rows.length := by
  have hmem : p.1 ∈ rows.map Prod.fst := List.mem_map_of_mem hp
  rw [(indexed_iff rows).mp h, List.mem_range] at hmem
  exact hmem

/-- Dropping index `i` from an `indexedFrom s` list is `eraseIdx`, or the list itself. -/
theorem removed_from {α : Type} (s i : Nat) (rows : List (Nat × α)) (h : indexedFrom s rows) :
    rows.filter (fun p => !(p.1 == i)) =
      if s ≤ i ∧ i < s + rows.length then rows.eraseIdx (i - s) else rows := by
  induction rows generalizing s with
  | nil =>
    rw [List.filter_nil, List.length_nil]
    split
    · next hfalse =>
      omega
    · rfl
  | cons p tail ih =>
    obtain ⟨hp, htail⟩ := indexedFrom_cons.mp h
    have iht := ih (s + 1) htail
    by_cases hle : s ≤ i
    · by_cases hin : i < s + (tail.length + 1)
      · have hcond : s ≤ i ∧ i < s + (p :: tail).length := by
          simpa [List.length_cons] using And.intro hle hin
        rw [ite_eq_left hcond]
        by_cases heq : i = s
        · have hdrop : ¬ ((!(p.1 == i)) = true) := by
            intro htrue
            rw [Bool.not_eq_true'] at htrue
            rw [hp, heq, beq_self_eq_true] at htrue
            exact Bool.false_ne_true htrue.symm
          rw [List.filter_cons_of_neg (p := fun (q : Nat × α) => !(q.1 == i)) hdrop]
          have htailOut : ¬ ((s + 1) ≤ i ∧ i < (s + 1) + tail.length) := by
            intro hc
            rw [heq] at hc
            omega
          rw [ite_eq_right htailOut] at iht
          have hzero : i - s = 0 := by rw [heq]; exact Nat.sub_self s
          rw [iht, hzero, List.eraseIdx_zero, List.tail_cons]
        · have hkeep : (!(p.1 == i)) = true := by
            rw [Bool.not_eq_true', hp]
            exact (beq_eq_false_iff_ne).mpr (by
              intro hs
              exact heq hs.symm)
          rw [List.filter_cons_of_pos (p := fun (q : Nat × α) => !(q.1 == i)) hkeep]
          have htailIn : (s + 1) ≤ i ∧ i < (s + 1) + tail.length := by
            omega
          rw [ite_eq_left htailIn] at iht
          rw [iht]
          have hsub : i - s = (i - (s + 1)) + 1 := by omega
          rw [hsub, List.eraseIdx_cons_succ]
      · have hcond : ¬ (s ≤ i ∧ i < s + (p :: tail).length) := by
          simp [List.length_cons]
          omega
        rw [ite_eq_right hcond]
        have hkeep : (!(p.1 == i)) = true := by
          rw [Bool.not_eq_true', hp]
          exact (beq_eq_false_iff_ne).mpr (by omega)
        rw [List.filter_cons_of_pos (p := fun (q : Nat × α) => !(q.1 == i)) hkeep]
        have htailOut : ¬ ((s + 1) ≤ i ∧ i < (s + 1) + tail.length) := by
          omega
        rw [ite_eq_right htailOut] at iht
        rw [iht]
    · have hcond : ¬ (s ≤ i ∧ i < s + (p :: tail).length) := by
        intro hc
        exact hle hc.1
      rw [ite_eq_right hcond]
      have hkeep : (!(p.1 == i)) = true := by
        rw [Bool.not_eq_true', hp]
        exact (beq_eq_false_iff_ne).mpr (by omega)
      rw [List.filter_cons_of_pos (p := fun (q : Nat × α) => !(q.1 == i)) hkeep]
      have htailOut : ¬ ((s + 1) ≤ i ∧ i < (s + 1) + tail.length) := by
        omega
      rw [ite_eq_right htailOut] at iht
      rw [iht]

theorem removed_rows {α : Type} (rows : List (Nat × α)) (h : indexed rows) (i : Nat) :
    rows.filter (fun p => !(p.1 == i)) =
      if i < rows.length then rows.eraseIdx i else rows := by
  have hrm := removed_from 0 i rows h
  by_cases hi : i < rows.length
  · have hc : 0 ≤ i ∧ i < 0 + rows.length := by
      exact And.intro (Nat.zero_le i) (by simpa using hi)
    rw [ite_eq_left hc] at hrm
    simpa [Nat.sub_zero, Nat.zero_add, hi] using hrm
  · have hc : ¬ (0 ≤ i ∧ i < 0 + rows.length) := by
      simpa [Nat.zero_add] using hi
    rw [ite_eq_right hc] at hrm
    simpa [hi] using hrm


theorem eq_singleton_of_all {α : Type} {l : List α} {x : α} (hnd : l.Nodup) (hx : x ∈ l)
    (hall : ∀ a ∈ l, a = x) : l = [x] := by
  cases l with
  | nil =>
    exact absurd hx List.not_mem_nil
  | cons a as =>
    have ha : a = x := hall a List.mem_cons_self
    have hasnil : as = [] := by
      cases as with
      | nil => rfl
      | cons b bs =>
        have hb : b = x := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnin := (List.nodup_cons.mp hnd).1
        have hmem : a ∈ b :: bs := by
          rw [ha, hb]
          exact List.mem_cons_self
        exact absurd hmem hnin
    simp [ha, hasnil]

theorem filter_mem_eq {α : Type} (rows : List (Nat × α)) (h : indexed rows) (i : Nat)
    (hi : i < rows.length) {p : Nat × α}
    (hp : p ∈ rows.filter (fun q => q.1 == i)) : p = rows[i] := by
  rw [List.mem_filter] at hp
  have hfst : p.1 = i := (beq_iff_eq).mp hp.2
  obtain ⟨j, hj, hjget⟩ := List.mem_iff_getElem.mp hp.1
  have hj1 : (rows[j]).1 = j := congrArg Prod.fst (indexed_get rows h j hj)
  have hji : j = i := by
    have : (rows[j]).1 = i := by
      rw [hjget]
      exact hfst
    rw [hj1] at this
    exact this
  cases hji
  exact hjget.symm


theorem restrict_index {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (i : Nat) :
    cat.eval (restrict (ofList rows) (fun p => p.1 == i)) =
      if hi : i < rows.length then [rows[i]] else [] := by
  rw [restrict_rows, ofList_rows rows (indexed_nodup rows h)]
  by_cases hi : i < rows.length
  · rw [dite_eq_left hi]
    have hnd := List.Pairwise.filter (fun q => q.1 == i) (indexed_nodup rows h)
    have hmem : rows[i] ∈ rows.filter (fun q => q.1 == i) := by
      rw [List.mem_filter]
      refine ⟨List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩, ?_⟩
      exact (beq_iff_eq).mpr (congrArg Prod.fst (indexed_get rows h i hi))
    exact eq_singleton_of_all hnd hmem (fun p hp => filter_mem_eq rows h i hi hp)
  · rw [dite_eq_right hi]
    rw [List.filter_eq_nil_iff]
    intro p hp
    rw [beq_iff_eq]
    intro hfst
    exact hi (hfst ▸ indexed_mem_fst rows h hp)

/-- After deleting index `i`, later keys move down by one. -/
def shiftKey {α : Type} (i : Nat) (p : Nat × α) : Nat × α :=
  if decide (i < p.1) then (p.1 - 1, p.2) else p

theorem shiftKey_of_lt {α : Type} {i : Nat} {p : Nat × α} (h : i < p.1) :
    shiftKey i p = (p.1 - 1, p.2) := by
  unfold shiftKey
  rw [ite_eq_left (decide_eq_true_eq.mpr h)]

theorem shiftKey_of_le {α : Type} {i : Nat} {p : Nat × α} (h : ¬ i < p.1) :
    shiftKey i p = p := by
  unfold shiftKey
  have hnot : ¬ (decide (i < p.1) = true) := by
    rw [decide_eq_true_eq]
    exact h
  rw [ite_eq_right hnot]

theorem shiftKey_snd {α : Type} (i : Nat) (p : Nat × α) : (shiftKey i p).2 = p.2 := by
  by_cases h : i < p.1
  · rw [shiftKey_of_lt h]
  · rw [shiftKey_of_le h]

/-- Every index is past `s`, so `shiftKey s` moves the block down to start at `s`. -/
theorem shiftKey_all_from {α : Type} (s : Nat) (rows : List (Nat × α))
    (h : indexedFrom (s + 1) rows) : indexedFrom s (rows.map (shiftKey s)) := by
  unfold indexedFrom at h ⊢
  rw [List.map_map, List.length_map]
  have hstep : rows.map (Prod.fst ∘ shiftKey s) =
      (rows.map Prod.fst).map (· - 1) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    have hmem : p.1 ∈ List.range' (s + 1) rows.length := by
      rw [← h]
      exact List.mem_map_of_mem hp
    have hlt : s < p.1 := by
      have := (List.mem_range'_1).mp hmem
      omega
    show (shiftKey s p).1 = p.1 - 1
    rw [shiftKey_of_lt hlt]
  rw [hstep, h]
  exact List.map_sub_range' (a := 1) (s := s + 1) (by omega) rows.length

theorem shiftedKey_from {α : Type} (s i : Nat) (rows : List (Nat × α))
    (h : indexedFrom s rows) (hs : s ≤ i) (hi : i < s + rows.length) :
    indexedFrom s ((rows.eraseIdx (i - s)).map (shiftKey i)) := by
  induction rows generalizing s with
  | nil =>
    simp at hi
    omega
  | cons p tail ih =>
    obtain ⟨hp, htail⟩ := indexedFrom_cons.mp h
    by_cases heq : i = s
    · rw [heq, Nat.sub_self, List.eraseIdx_zero]
      exact shiftKey_all_from s tail htail
    · have hsub : i - s = (i - (s + 1)) + 1 := by omega
      rw [hsub, List.eraseIdx_cons_succ, List.map_cons]
      have hpshift : shiftKey i p = p := by
        apply shiftKey_of_le
        rw [hp]
        omega
      rw [hpshift, indexedFrom_cons]
      have hs1 : s + 1 ≤ i := by omega
      have hi1 : i < s + 1 + tail.length := by
        simp [List.length_cons] at hi
        omega
      exact ⟨hp, ih (s := s + 1) htail hs1 hi1⟩

theorem indexed_erase_shift {α : Type} (rows : List (Nat × α)) (h : indexed rows) (i : Nat)
    (hi : i < rows.length) : indexed ((rows.eraseIdx i).map (shiftKey i)) := by
  have hfrom := shiftedKey_from 0 i rows h (Nat.zero_le i) (by simpa [Nat.zero_add] using hi)
  simpa [indexed, Nat.sub_zero] using hfrom

theorem indexed_append {α : Type} (rows : List (Nat × α)) (h : indexed rows) (a : α) :
    indexed (rows ++ [(rows.length, a)]) := by
  rw [indexed_iff, List.map_append, List.length_append, List.length_singleton,
    List.map_singleton]
  rw [(indexed_iff rows).mp h]
  exact (List.range_succ (n := rows.length)).symm

theorem indexed_append_nodup {α : Type} (rows : List (Nat × α)) (h : indexed rows) (a : α) :
    (rows ++ [(rows.length, a)]).Nodup :=
  indexed_nodup _ (indexed_append rows h a)

/-- `union` of an indexed list with one new key at `rows.length`. -/
theorem union_indexed_row {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (q : Query (Nat × α)) (a : α)
    (hq : cat.eval q = [(rows.length, a)]) :
    cat.eval (union (ofList rows) q) = rows ++ [(rows.length, a)] := by
  rw [union_rows, ofList_rows rows (indexed_nodup rows h), hq]
  apply eraseDups_eq_self
  rw [List.nodup_append]
  refine ⟨indexed_nodup rows h, by simp, ?_⟩
  intro x hx y hy heq
  simp at hy
  rw [hy] at heq
  have hlen : x.1 = rows.length := congrArg Prod.fst heq
  have hmem : rows.length ∈ rows.map Prod.fst := by
    rw [← hlen]
    exact List.mem_map_of_mem hx
  rw [(indexed_iff rows).mp h, List.mem_range] at hmem
  exact Nat.lt_irrefl _ hmem

/-- `union` with `atCount` appends one row at the counted length. -/
theorem union_atCount {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (a : α) :
    cat.eval (union (ofList rows) (atCount (ofList rows) a)) =
      rows ++ [(rows.length, a)] := by
  exact union_indexed_row rows h (atCount (ofList rows) a) a
    (by rw [atCount_rows, ofList_rows rows (indexed_nodup rows h)])

/-- Delete index `i` and move later keys down, on an indexed list. -/
theorem delete_shift {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (i : Nat) (hi : i < rows.length) :
    cat.eval (update (delete (ofList rows) (fun p => p.1 == i))
        (fun p => decide (i < p.1)) (shiftKey i)) =
      (rows.eraseIdx i).map (shiftKey i) := by
  rw [update_rows, delete_rows, ofList_rows rows (indexed_nodup rows h)]
  have hfun : (rows.filter (fun p => !(p.1 == i))).map
        (fun b => if decide (i < b.1) then shiftKey i b else b) =
      (rows.filter (fun p => !(p.1 == i))).map (shiftKey i) := by
    apply List.map_congr_left
    intro b _
    by_cases hb : i < b.1
    · rw [ite_eq_left (decide_eq_true_eq.mpr hb), shiftKey_of_lt hb]
    · have hnot : ¬ (decide (i < b.1) = true) := by
        rw [decide_eq_true_eq]
        exact hb
      rw [ite_eq_right hnot, shiftKey_of_le hb]
  rw [hfun, removed_rows rows h i, ite_eq_left hi]
  exact eraseDups_eq_self (indexed_nodup _ (indexed_erase_shift rows h i hi))

theorem indexed_map_fst {α : Type} (rows : List (Nat × α)) (h : indexed rows)
    (f : Nat × α → Nat × α) (hf : ∀ p, (f p).1 = p.1) : indexed (rows.map f) := by
  rw [indexed_iff, List.map_map, List.length_map]
  have hstep : rows.map (Prod.fst ∘ f) = rows.map Prod.fst := by
    apply List.map_congr_left
    intro p _
    show (f p).1 = p.1
    exact hf p
  rw [hstep, (indexed_iff rows).mp h]

/-- A key-preserving `update` of an indexed list drops `eraseDups`. -/
theorem update_indexed {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (p : Nat × α → Bool)
    (f : Nat × α → Nat × α) (hf : ∀ a, (f a).1 = a.1) :
    cat.eval (update (ofList rows) p f) =
      rows.map (fun b => if p b then f b else b) := by
  rw [update_rows, ofList_rows rows (indexed_nodup rows h)]
  apply eraseDups_eq_self
  apply indexed_nodup
  apply indexed_map_fst rows h (fun b => if p b then f b else b)
  intro a
  by_cases hc : p a = true
  · rw [ite_eq_left hc]
    exact hf a
  · rw [ite_eq_right hc]

/-- `Prod.snd` commutes with `eraseIdx`. -/
theorem map_snd_eraseIdx {α : Type} (i : Nat) (rows : List (Nat × α)) :
    (rows.eraseIdx i).map Prod.snd = (rows.map Prod.snd).eraseIdx i := by
  rw [List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_take, List.map_drop,
    ← List.eraseIdx_eq_take_drop_succ]

/-- A stored pair is the payload of the rows that share its key. -/
theorem mem_snd_atKey {α : Type} (i : Nat) (a : α) (rows : List (Nat × α))
    (hm : (i, a) ∈ rows) :
    a ∈ (rows.filter (fun p => p.1 == i)).map Prod.snd :=
  List.mem_map.mpr ⟨(i, a), List.mem_filter.mpr ⟨hm, beq_self_eq_true i⟩, rfl⟩

/-- A conditional map that never takes the branch is the list. -/
theorem map_ite_id {α : Type} (rows : List α) (pred : α → Bool) (f : α → α)
    (hoff : ∀ b, b ∈ rows → pred b = false) :
    (rows.map fun b => if pred b then f b else b) = rows := by
  simpa [List.map_id] using
    List.map_congr_left
      (f := fun b => if pred b then f b else b) (g := id) (l := rows)
      fun b hb => by
        have hnot : ¬ (pred b = true) := by
          rw [hoff b hb]
          exact Bool.false_ne_true
        rw [ite_eq_right hnot]
        rfl

/-- The predicate is false on a conditional map when it is false on each image. -/
theorem mem_map_ite_false {α : Type} (rows : List α) (pred : α → Bool) (f : α → α)
    (hf : ∀ b, pred b = true → pred (f b) = false) :
    ∀ p, p ∈ rows.map (fun b => if pred b then f b else b) → pred p = false := by
  intro p hp
  obtain ⟨b, _, hq⟩ := List.mem_map.mp hp
  rw [← hq]
  by_cases hop : pred b = true
  · rw [ite_eq_left hop]
    exact hf b hop
  · rw [ite_eq_right hop]
    exact Bool.eq_false_iff.mpr hop

theorem snd_erase_shift {α : Type} (i : Nat) (rows : List (Nat × α)) :
    ((rows.eraseIdx i).map (shiftKey i)).map Prod.snd =
      (rows.map Prod.snd).eraseIdx i := by
  rw [List.map_map]
  have hmap : (rows.eraseIdx i).map (Prod.snd ∘ shiftKey i) =
      (rows.eraseIdx i).map Prod.snd := by
    apply List.map_congr_left
    intro p _
    show (shiftKey i p).2 = p.2
    exact shiftKey_snd i p
  rw [hmap, map_snd_eraseIdx]

theorem singular_index_hit {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (i : Nat) (hi : i < rows.length) :
    cat.eval (singular (restrict (ofList rows) (fun p => p.1 == i))) = [1] := by
  refine singular_one _ rows[i] ?_
  rw [restrict_index rows h i, dite_eq_left hi]

theorem singular_index_miss {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (i : Nat) (hi : ¬ i < rows.length) :
    cat.eval (singular (restrict (ofList rows) (fun p => p.1 == i))) = [] := by
  refine singular_ne_one _ ?_
  rw [restrict_index rows h i, dite_eq_right hi]
  simp

theorem pick_index_hit {α β : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (i : Nat) (hi : i < rows.length)
    (yes no : Query β) :
    cat.eval (pick (singular (restrict (ofList rows) (fun p => p.1 == i))) yes no) =
      cat.eval yes :=
  pick_singular_one _ rows[i] yes no (by rw [restrict_index rows h i, dite_eq_left hi])

theorem pick_index_miss {α β : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : indexed rows) (i : Nat) (hi : ¬ i < rows.length)
    (yes no : Query β) :
    cat.eval (pick (singular (restrict (ofList rows) (fun p => p.1 == i))) yes no) =
      cat.eval no := by
  refine pick_singular_miss _ yes no ?_
  rw [restrict_index rows h i, dite_eq_right hi]
  simp

/-- A nonempty dense block that starts at `s` takes its next key from that start. -/
theorem freshKey_cons_from {α : Type} (s : Nat) (p : Nat × α) (rows : List (Nat × α))
    (h : indexedFrom s (p :: rows)) : freshKey (p :: rows) = s + rows.length + 1 := by
  match rows with
  | [] =>
    obtain ⟨hp, _⟩ := indexedFrom_cons.mp h
    simp [freshKey, hp, List.length_nil, Nat.max_eq_left (Nat.zero_le (s + 1))]
  | q :: qs =>
    obtain ⟨hp, htail⟩ := indexedFrom_cons.mp h
    have hq : freshKey (q :: qs) = (s + 1) + qs.length + 1 :=
      freshKey_cons_from (s + 1) q qs htail
    rw [freshKey.eq_2, hp, hq, List.length_cons]
    rw [Nat.max_eq_right (by omega)]
    omega

/-- A dense list that starts at `0` takes its next key from its length. -/
theorem freshKey_indexed {α : Type} (rows : List (Nat × α)) (h : indexed rows) :
    freshKey rows = rows.length := by
  cases rows with
  | nil =>
    simp [freshKey]
  | cons p ps =>
    simpa [List.length_cons, Nat.zero_add] using freshKey_cons_from 0 p ps h

/-- Keys of `rows` are unique. Order is the relvar order, not `0 .. length`. -/
def keyed {α : Type} (rows : List (Nat × α)) : Prop :=
  (rows.map Prod.fst).Nodup

theorem keyed_nil {α : Type} : keyed ([] : List (Nat × α)) := by
  simp [keyed]

theorem indexed_keyed {α : Type} (rows : List (Nat × α)) (h : indexed rows) :
    keyed rows := by
  unfold keyed
  rw [(indexed_iff rows).mp h]
  exact List.nodup_range

theorem keyed_nodup {α : Type} (rows : List (Nat × α)) (h : keyed rows) :
    rows.Nodup :=
  List.Pairwise.of_map Prod.fst
    (fun a b (hne : a.1 ≠ b.1) => fun heq => hne (congrArg Prod.fst heq)) h

theorem keyed_filter {α : Type} (rows : List (Nat × α)) (h : keyed rows)
    (p : Nat × α → Bool) : keyed (rows.filter p) := by
  unfold keyed at h ⊢
  induction rows with
  | nil =>
    simp
  | cons a as ih =>
    rw [List.map_cons] at h
    have hcons := List.nodup_cons.mp h
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hcons.2⟩
      intro hmem
      apply hcons.1
      obtain ⟨b, hb, hb1⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, hb1⟩
    · exact ih hcons.2

/-- One stored key is that one row. -/
theorem keyed_filter_key {α : Type} (rows : List (Nat × α)) (h : keyed rows)
    (i : Nat) (a : α) (hm : (i, a) ∈ rows) :
    rows.filter (fun p => p.1 == i) = [(i, a)] := by
  induction rows with
  | nil =>
    exact absurd hm List.not_mem_nil
  | cons p ps ih =>
    unfold keyed at h
    rw [List.map_cons] at h
    have hnodup := List.nodup_cons.mp h
    have hps : keyed ps := hnodup.2
    cases List.mem_cons.mp hm with
    | inl heq =>
      cases heq
      have hpos : (((i, a).1 == i) = true) := beq_self_eq_true i
      rw [List.filter_cons_of_pos (p := fun q : Nat × α => q.1 == i) hpos]
      have htail : ps.filter (fun q => q.1 == i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        rw [beq_iff_eq]
        intro hqeq
        have hmem : i ∈ ps.map Prod.fst := by
          rw [← hqeq]
          exact List.mem_map_of_mem (f := Prod.fst) hq
        exact hnodup.1 hmem
      simp [htail]
    | inr htail =>
      have hneg : ¬ ((p.1 == i) = true) := by
        intro htrue
        have heq : p.1 = i := (beq_iff_eq).mp htrue
        have hmem : p.1 ∈ ps.map Prod.fst := by
          rw [heq]
          exact List.mem_map_of_mem (f := Prod.fst) htail
        exact hnodup.1 hmem
      rw [List.filter_cons_of_neg (p := fun q : Nat × α => q.1 == i) hneg]
      exact ih hps htail

theorem keyed_map_fst {α : Type} (rows : List (Nat × α)) (h : keyed rows)
    (f : Nat × α → Nat × α) (hf : ∀ p, (f p).1 = p.1) : keyed (rows.map f) := by
  unfold keyed at h ⊢
  rw [List.map_map]
  have hstep : rows.map (Prod.fst ∘ f) = rows.map Prod.fst := by
    apply List.map_congr_left
    intro p _
    exact hf p
  rw [hstep]
  exact h

theorem keyed_append_fresh {α : Type} (rows : List (Nat × α)) (h : keyed rows)
    (a : α) : keyed (rows ++ [(freshKey rows, a)]) := by
  unfold keyed at h ⊢
  rw [List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨h, by simp, ?_⟩
  intro k hk y hy heq
  simp at hy
  rw [hy] at heq
  obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hk
  have hlt := freshKey_mem hp
  rw [hp1, heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-- `union` of a key-unique list with its next key appends that row. -/
theorem union_keyed_row {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : keyed rows) (q : Query (Nat × α)) (a : α)
    (hq : cat.eval q = [(freshKey rows, a)]) :
    cat.eval (union (ofList rows) q) = rows ++ [(freshKey rows, a)] := by
  rw [union_rows, ofList_rows rows (keyed_nodup rows h), hq]
  apply eraseDups_eq_self
  rw [List.nodup_append]
  refine ⟨keyed_nodup rows h, by simp, ?_⟩
  intro x hx y hy heq
  simp at hy
  rw [hy] at heq
  have hfst : x.1 = freshKey rows := congrArg Prod.fst heq
  have hlt := freshKey_mem hx
  rw [hfst] at hlt
  exact Nat.lt_irrefl _ hlt

/-- A key-preserving `update` of a key-unique list drops `eraseDups`. -/
theorem update_keyed {α : Type} [BEq α] [LawfulBEq α] {cat : Catalog}
    (rows : List (Nat × α)) (h : keyed rows) (p : Nat × α → Bool)
    (f : Nat × α → Nat × α) (hf : ∀ a, (f a).1 = a.1) :
    cat.eval (update (ofList rows) p f) =
      rows.map (fun b => if p b then f b else b) := by
  rw [update_rows, ofList_rows rows (keyed_nodup rows h)]
  apply eraseDups_eq_self
  apply keyed_nodup
  apply keyed_map_fst rows h (fun b => if p b then f b else b)
  intro a
  by_cases hc : p a = true
  · rw [ite_eq_left hc]
    exact hf a
  · rw [ite_eq_right hc]

/-- A payload property at `i` survives appending one row. -/
theorem atKey_append {α : Type} (i : Nat) (P : α → Prop)
    (rows : List (Nat × α)) (row : Nat × α)
    (h : ∃ a, (i, a) ∈ rows ∧ P a) :
    ∃ a, (i, a) ∈ rows ++ [row] ∧ P a := by
  obtain ⟨a, hmem, hP⟩ := h
  exact ⟨a, List.mem_append_left _ hmem, hP⟩

/-- A payload property at `i` survives a map that leaves that row in place. -/
theorem atKey_map {α : Type} (i : Nat) (P : α → Prop)
    (rows : List (Nat × α)) (f : Nat × α → Nat × α)
    (h : ∃ a, (i, a) ∈ rows ∧ P a ∧ f (i, a) = (i, a)) :
    ∃ a, (i, a) ∈ rows.map f ∧ P a := by
  obtain ⟨a, hmem, hP, hf⟩ := h
  refine ⟨a, ?_, hP⟩
  have hmap : f (i, a) ∈ rows.map f := List.mem_map_of_mem (f := f) hmem
  rw [hf] at hmap
  exact hmap

/-- A payload property at `i` survives deleting a different key. -/
theorem atKey_filter_ne {α : Type} (i j : Nat) (P : α → Prop)
    (rows : List (Nat × α)) (hne : i ≠ j)
    (h : ∃ a, (i, a) ∈ rows ∧ P a) :
    ∃ a, (i, a) ∈ rows.filter (fun p => !(p.1 == j)) ∧ P a := by
  obtain ⟨a, hmem, hP⟩ := h
  refine ⟨a, ?_, hP⟩
  rw [List.mem_filter]
  refine ⟨hmem, ?_⟩
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  exact hne

/-- A payload property of the image at `i` survives a map that keeps that key. -/
theorem atKey_map_keep {α : Type} (i : Nat) (P : α → Prop)
    (rows : List (Nat × α)) (f : Nat × α → Nat × α)
    (h : ∃ a, (i, a) ∈ rows ∧ (f (i, a)).1 = i ∧ P (f (i, a)).2) :
    ∃ b, (i, b) ∈ rows.map f ∧ P b := by
  obtain ⟨a, hmem, hfst, hP⟩ := h
  refine ⟨(f (i, a)).2, ?_, hP⟩
  have hmap : f (i, a) ∈ rows.map f := List.mem_map_of_mem (f := f) hmem
  have heq : f (i, a) = (i, (f (i, a)).2) := by
    apply Prod.ext
    · exact hfst
    · rfl
  rw [heq] at hmap
  exact hmap

end Rel

end Web
