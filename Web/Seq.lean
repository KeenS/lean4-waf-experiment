/-
A sequence that shares unchanged branches.
`push`, `set`, and `erase` rebuild the nodes on the path to the edit and
leave every other node in place. Each node keeps the count of its leaves,
so the walk does not scan the sequence. `link` and `join` keep the path short.
-/

namespace Web

/-- One leaf per element. `count` is the number of leaves in the node. -/
inductive PTree (α : Type) where
  | leaf (a : α)
  | node (count : Nat) (l r : PTree α)

namespace PTree

def card : PTree α → Nat
  | .leaf _ => 1
  | .node n _ _ => n

def toList : PTree α → List α
  | .leaf a => [a]
  | .node _ l r => l.toList ++ r.toList

def height : PTree α → Nat
  | .leaf _ => 0
  | .node _ l r => max l.height r.height + 1

/-- `count` is the sum of the children. -/
def Inv : PTree α → Prop
  | .leaf _ => True
  | .node n l r => l.Inv ∧ r.Inv ∧ n = l.card + r.card

def bin (l r : PTree α) : PTree α :=
  .node (l.card + r.card) l r

def delta : Nat := 3
def ratio : Nat := 2

def link (l r : PTree α) : PTree α :=
  if _ : r.card > delta * l.card then
    match r with
    | .leaf _ => bin l r
    | .node _ rl rr =>
      if _ : rl.card < ratio * rr.card then
        bin (bin l rl) rr
      else
        match rl with
        | .leaf _ => bin (bin l rl) rr
        | .node _ rll rlr => bin (bin l rll) (bin rlr rr)
  else if _ : l.card > delta * r.card then
    match l with
    | .leaf _ => bin l r
    | .node _ ll lr =>
      if _ : lr.card < ratio * ll.card then
        bin ll (bin lr r)
      else
        match lr with
        | .leaf _ => bin ll (bin lr r)
        | .node _ lrl lrr => bin (bin ll lrl) (bin lrr r)
  else
    bin l r

def join (l r : PTree α) : PTree α :=
  if _ : r.card > delta * l.card then
    match r with
    | .leaf _ => bin l r
    | .node _ rl rr => link (join l rl) rr
  else if _ : l.card > delta * r.card then
    match l with
    | .leaf _ => bin l r
    | .node _ ll lr => link ll (join lr r)
  else
    bin l r
termination_by sizeOf l + sizeOf r
decreasing_by all_goals decreasing_tactic

def get? (t : PTree α) (i : Nat) : Option α :=
  match t with
  | .leaf a => if _ : i = 0 then some a else none
  | .node _ l r => if _ : i < l.card then l.get? i else r.get? (i - l.card)

def set (t : PTree α) (i : Nat) (a : α) : PTree α :=
  match t with
  | .leaf _ => if _ : i = 0 then .leaf a else t
  | .node n l r =>
    if _ : i < l.card then .node n (l.set i a) r else .node n l (r.set (i - l.card) a)

def erase? (t : PTree α) (i : Nat) : Option (PTree α) :=
  match t with
  | .leaf _ => if _ : i = 0 then none else some t
  | .node _ l r =>
    if _ : i < l.card then
      match l.erase? i with
      | none => some r
      | some l' => some (join l' r)
    else
      match r.erase? (i - l.card) with
      | none => some l
      | some r' => some (join l r')

def pushTree (t : PTree α) (a : α) : PTree α :=
  join t (.leaf a)

theorem inv_children {n : Nat} {l r : PTree α} (h : Inv (.node n l r)) :
    l.Inv ∧ r.Inv ∧ n = l.card + r.card := by
  simpa [Inv] using h

theorem card_len (t : PTree α) (h : Inv t) : t.card = t.toList.length := by
  induction t with
  | leaf _ => simp [card, toList]
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, hn⟩ := inv_children h
    rw [show (node n l r).card = n from rfl, toList, List.length_append, hn, ihl hl, ihr hr]

theorem inv_bin (l r : PTree α) (hl : Inv l) (hr : Inv r) : Inv (bin l r) := by
  simp [Inv, bin, card, hl, hr]

theorem toList_bin (l r : PTree α) : (bin l r).toList = l.toList ++ r.toList := by
  simp [bin, toList]

theorem toList_link (l r : PTree α) : (link l r).toList = l.toList ++ r.toList := by
  by_cases hR : r.card > delta * l.card
  · cases r with
    | leaf _ => simp [link, hR, toList_bin]
    | node _ rl rr =>
      by_cases hIn : rl.card < ratio * rr.card
      · simp [link, hR, hIn, bin, toList, List.append_assoc]
      · cases rl with
        | leaf _ => simp [link, hR, hIn, bin, toList, List.append_assoc]
        | node _ _ _ => simp [link, hR, hIn, bin, toList, List.append_assoc]
  · by_cases hL : l.card > delta * r.card
    · cases l with
      | leaf _ => simp [link, hR, hL, toList_bin]
      | node _ ll lr =>
        by_cases hIn : lr.card < ratio * ll.card
        · simp [link, hR, hL, hIn, bin, toList, List.append_assoc]
        · cases lr with
          | leaf _ => simp [link, hR, hL, hIn, bin, toList, List.append_assoc]
          | node _ _ _ => simp [link, hR, hL, hIn, bin, toList, List.append_assoc]
    · simp [link, hR, hL, toList_bin]

theorem inv_link (l r : PTree α) (hl : Inv l) (hr : Inv r) : Inv (link l r) := by
  by_cases hR : r.card > delta * l.card
  · cases r with
    | leaf _ =>
      simp [link, hR]
      exact inv_bin _ _ hl hr
    | node _ rl rr =>
      obtain ⟨hrl, hrr, _⟩ := inv_children hr
      by_cases hIn : rl.card < ratio * rr.card
      · simpa [link, hR, hIn] using inv_bin _ _ (inv_bin _ _ hl hrl) hrr
      · cases rl with
        | leaf _ => simpa [link, hR, hIn] using inv_bin _ _ (inv_bin _ _ hl hrl) hrr
        | node _ rll rlr =>
          obtain ⟨hrll, hrlr, _⟩ := inv_children hrl
          simpa [link, hR, hIn] using inv_bin _ _ (inv_bin _ _ hl hrll) (inv_bin _ _ hrlr hrr)
  · by_cases hL : l.card > delta * r.card
    · cases l with
      | leaf _ =>
        simp [link, hR, hL]
        exact inv_bin _ _ hl hr
      | node _ ll lr =>
        obtain ⟨hll, hlr, _⟩ := inv_children hl
        by_cases hIn : lr.card < ratio * ll.card
        · simpa [link, hR, hL, hIn] using inv_bin _ _ hll (inv_bin _ _ hlr hr)
        · cases lr with
          | leaf _ => simpa [link, hR, hL, hIn] using inv_bin _ _ hll (inv_bin _ _ hlr hr)
          | node _ lrl lrr =>
            obtain ⟨hlrl, hlrr, _⟩ := inv_children hlr
            simpa [link, hR, hL, hIn] using inv_bin _ _ (inv_bin _ _ hll hlrl) (inv_bin _ _ hlrr hr)
    · simp [link, hR, hL]
      exact inv_bin _ _ hl hr

theorem toList_join (l r : PTree α) : (join l r).toList = l.toList ++ r.toList := by
  by_cases hR : r.card > delta * l.card
  · cases r with
    | leaf _ => simp [join, hR, toList_bin]
    | node n rl rr =>
      have hjoin : join l (node n rl rr) = link (join l rl) rr := by
        conv =>
          lhs
          unfold join
        rw [dite_eq_left hR]
      rw [hjoin, toList_link, toList_join l rl, toList]
      simp [List.append_assoc]
  · by_cases hL : l.card > delta * r.card
    · cases l with
      | leaf _ => simp [join, hR, hL, toList_bin]
      | node n ll lr =>
        have hjoin : join (node n ll lr) r = link ll (join lr r) := by
          conv =>
            lhs
            unfold join
          rw [dite_eq_right hR, dite_eq_left hL]
        rw [hjoin, toList_link, toList_join lr r, toList]
        simp [List.append_assoc]
    · simp [join, hR, hL, toList_bin]
termination_by sizeOf l + sizeOf r
decreasing_by all_goals decreasing_tactic

theorem inv_join (l r : PTree α) (hl : Inv l) (hr : Inv r) : Inv (join l r) := by
  by_cases hR : r.card > delta * l.card
  · cases r with
    | leaf _ =>
      simp [join, hR]
      exact inv_bin _ _ hl hr
    | node n rl rr =>
      obtain ⟨hrl, hrr, _⟩ := inv_children hr
      have hjoin : join l (node n rl rr) = link (join l rl) rr := by
        conv =>
          lhs
          unfold join
        rw [dite_eq_left hR]
      rw [hjoin]
      exact inv_link _ _ (inv_join l rl hl hrl) hrr
  · by_cases hL : l.card > delta * r.card
    · cases l with
      | leaf _ =>
        simp [join, hR, hL]
        exact inv_bin _ _ hl hr
      | node n ll lr =>
        obtain ⟨hll, hlr, _⟩ := inv_children hl
        have hjoin : join (node n ll lr) r = link ll (join lr r) := by
          conv =>
            lhs
            unfold join
          rw [dite_eq_right hR, dite_eq_left hL]
        rw [hjoin]
        exact inv_link _ _ hll (inv_join lr r hlr hr)
    · simp [join, hR, hL]
      exact inv_bin _ _ hl hr
termination_by sizeOf l + sizeOf r
decreasing_by all_goals decreasing_tactic

theorem card_set (t : PTree α) (i : Nat) (a : α) : (t.set i a).card = t.card := by
  induction t generalizing i with
  | leaf _ =>
    by_cases hi : i = 0
    · simp [set, hi, card]
    · simp [set, hi]
  | node n l r _ _ =>
    by_cases hi : i < l.card
    · have hs : (node n l r).set i a = node n (l.set i a) r := by simp [set, hi]
      simp [hs, card]
    · have hs : (node n l r).set i a = node n l (r.set (i - l.card) a) := by simp [set, hi]
      simp [hs, card]

theorem get?_eq (t : PTree α) (i : Nat) (h : Inv t) : t.get? i = t.toList[i]? := by
  induction t generalizing i with
  | leaf a =>
    simp [get?, toList, List.getElem?_singleton]
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := inv_children h
    by_cases hi : i < l.card
    · have hg : (node n l r).get? i = l.get? i := by simp [get?, hi]
      rw [hg, ihl i hl, toList, List.getElem?_append_left (by rw [← card_len l hl]; exact hi)]
    · have hg : (node n l r).get? i = r.get? (i - l.card) := by simp [get?, hi]
      rw [hg, ihr (i - l.card) hr, toList]
      rw [List.getElem?_append_right (by rw [← card_len l hl]; exact Nat.le_of_not_lt hi)]
      rw [card_len l hl]

theorem inv_set (t : PTree α) (i : Nat) (a : α) (h : Inv t) : Inv (t.set i a) := by
  induction t generalizing i with
  | leaf _ =>
    by_cases hi : i = 0
    · simp [set, hi, Inv]
    · simpa [set, hi] using h
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, hn⟩ := inv_children h
    by_cases hi : i < l.card
    · have hs : (node n l r).set i a = node n (l.set i a) r := by simp [set, hi]
      rw [hs]
      exact ⟨ihl i hl, hr, by rw [card_set, hn]⟩
    · have hs : (node n l r).set i a = node n l (r.set (i - l.card) a) := by simp [set, hi]
      rw [hs]
      exact ⟨hl, ihr (i - l.card) hr, by rw [card_set, hn]⟩

theorem toList_set (t : PTree α) (i : Nat) (a : α) (h : Inv t) :
    (t.set i a).toList = t.toList.set i a := by
  induction t generalizing i with
  | leaf b =>
    by_cases hi : i = 0
    · simp [set, hi, toList]
    · have hle : [b].length ≤ i := by simpa using Nat.one_le_iff_ne_zero.mpr hi
      simp [set, hi, toList, List.set_eq_of_length_le hle]
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := inv_children h
    by_cases hi : i < l.card
    · have hs : (node n l r).set i a = node n (l.set i a) r := by simp [set, hi]
      rw [hs, toList, ihl i hl, toList,
        List.set_append_left _ _ (by rw [← card_len l hl]; exact hi)]
    · have hs : (node n l r).set i a = node n l (r.set (i - l.card) a) := by simp [set, hi]
      rw [hs, toList, ihr (i - l.card) hr, toList,
        List.set_append_right _ _ (by rw [← card_len l hl]; exact Nat.le_of_not_lt hi),
        card_len l hl]

theorem get?_set_self (t : PTree α) (i : Nat) (a b : α) (h : t.get? i = some b) :
    (t.set i a).get? i = some a := by
  induction t generalizing i with
  | leaf _ =>
    by_cases hi : i = 0
    · simp [get?, set, hi]
    · simp [get?, hi] at h
  | node n l r ihl ihr =>
    by_cases hi : i < l.card
    · have hg : (node n l r).get? i = l.get? i := by simp [get?, hi]
      rw [hg] at h
      have hs : (node n l r).set i a = node n (l.set i a) r := by simp [set, hi]
      have hg' : (node n (l.set i a) r).get? i = (l.set i a).get? i := by
        simp [get?, card_set l i a, hi]
      rw [hs, hg', ihl i h]
    · have hg : (node n l r).get? i = r.get? (i - l.card) := by simp [get?, hi]
      rw [hg] at h
      have hs : (node n l r).set i a = node n l (r.set (i - l.card) a) := by simp [set, hi]
      have hg' : (node n l (r.set (i - l.card) a)).get? i =
          (r.set (i - l.card) a).get? (i - l.card) := by simp [get?, hi]
      rw [hs, hg', ihr (i - l.card) h]

theorem get?_set_ne (t : PTree α) (i j : Nat) (a : α) (hne : i ≠ j) :
    (t.set j a).get? i = t.get? i := by
  induction t generalizing i j with
  | leaf _ =>
    by_cases hj : j = 0
    · by_cases hi : i = 0
      · exact absurd (hi.trans hj.symm) hne
      · simp [set, get?, hj, hi]
    · simp [set, hj]
  | node n l r ihl ihr =>
    by_cases hj : j < l.card
    · by_cases hi : i < l.card
      · have hs : (node n l r).set j a = node n (l.set j a) r := by simp [set, hj]
        have hgl : (node n l r).get? i = l.get? i := by simp [get?, hi]
        have hgr : (node n (l.set j a) r).get? i = (l.set j a).get? i := by
          simp [get?, card_set l j a, hi]
        rw [hs, hgr, hgl, ihl i j hne]
      · have hs : (node n l r).set j a = node n (l.set j a) r := by simp [set, hj]
        have hgl : (node n l r).get? i = r.get? (i - l.card) := by simp [get?, hi]
        have hgr : (node n (l.set j a) r).get? i = r.get? (i - l.card) := by
          simp [get?, card_set l j a, hi]
        rw [hs, hgr, hgl]
    · by_cases hi : i < l.card
      · have hs : (node n l r).set j a = node n l (r.set (j - l.card) a) := by simp [set, hj]
        have hgl : (node n l r).get? i = l.get? i := by simp [get?, hi]
        have hgr : (node n l (r.set (j - l.card) a)).get? i = l.get? i := by simp [get?, hi]
        rw [hs, hgr, hgl]
      · have hne' : i - l.card ≠ j - l.card := by
          intro eq
          exact hne (by omega)
        have hs : (node n l r).set j a = node n l (r.set (j - l.card) a) := by simp [set, hj]
        have hgl : (node n l r).get? i = r.get? (i - l.card) := by simp [get?, hi]
        have hgr : (node n l (r.set (j - l.card) a)).get? i =
            (r.set (j - l.card) a).get? (i - l.card) := by simp [get?, hi]
        rw [hs, hgr, hgl, ihr (i - l.card) (j - l.card) hne']

theorem set_same (t : PTree α) (i : Nat) (a : α) (h : t.get? i = some a) : t.set i a = t := by
  induction t generalizing i with
  | leaf _ =>
    by_cases hi : i = 0
    · simp [get?, hi] at h
      simp [set, hi, h]
    · simp [get?, hi] at h
  | node n l r ihl ihr =>
    by_cases hi : i < l.card
    · have hg : (node n l r).get? i = l.get? i := by simp [get?, hi]
      rw [hg] at h
      have hs : (node n l r).set i a = node n (l.set i a) r := by simp [set, hi]
      rw [hs, ihl i h]
    · have hg : (node n l r).get? i = r.get? (i - l.card) := by simp [get?, hi]
      rw [hg] at h
      have hs : (node n l r).set i a = node n l (r.set (i - l.card) a) := by simp [set, hi]
      rw [hs, ihr (i - l.card) h]

theorem erase?_none {t : PTree α} {i : Nat} (h : t.erase? i = none) :
    ∃ a, t = .leaf a ∧ i = 0 := by
  cases t with
  | leaf a =>
    by_cases hi : i = 0
    · exact ⟨a, rfl, hi⟩
    · simp [erase?, hi] at h
  | node _ l r =>
    by_cases hi : i < l.card
    · cases heL : l.erase? i with
      | none => simp [erase?, hi, heL] at h
      | some _ => simp [erase?, hi, heL] at h
    · cases heR : r.erase? (i - l.card) with
      | none => simp [erase?, hi, heR] at h
      | some _ => simp [erase?, hi, heR] at h

theorem erase?_some_inv (t : PTree α) (i : Nat) (t' : PTree α) (h : Inv t)
    (he : t.erase? i = some t') : Inv t' := by
  induction t generalizing i t' with
  | leaf _ =>
    by_cases hi : i = 0
    · simp [erase?, hi] at he
    · simp [erase?, hi] at he
      cases he
      simpa using h
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := inv_children h
    by_cases hi : i < l.card
    · cases heL : l.erase? i with
      | none =>
        simp [erase?, hi, heL] at he
        cases he
        exact hr
      | some l' =>
        simp [erase?, hi, heL] at he
        cases he
        exact inv_join _ _ (ihl i l' hl heL) hr
    · cases heR : r.erase? (i - l.card) with
      | none =>
        simp [erase?, hi, heR] at he
        cases he
        exact hl
      | some r' =>
        simp [erase?, hi, heR] at he
        cases he
        exact inv_join _ _ hl (ihr (i - l.card) r' hr heR)

theorem erase?_some_toList (t : PTree α) (i : Nat) (t' : PTree α) (h : Inv t)
    (he : t.erase? i = some t') : t'.toList = t.toList.eraseIdx i := by
  induction t generalizing i t' with
  | leaf a =>
    by_cases hi : i = 0
    · simp [erase?, hi] at he
    · simp [erase?, hi] at he
      cases he
      have hle : [a].length ≤ i := by simpa using Nat.one_le_iff_ne_zero.mpr hi
      simp [toList, List.eraseIdx_of_length_le hle]
  | node n l r ihl ihr =>
    obtain ⟨hl, hr, _⟩ := inv_children h
    by_cases hi : i < l.card
    · cases heL : l.erase? i with
      | none =>
        simp [erase?, hi, heL] at he
        cases he
        obtain ⟨a, hl', hi0⟩ := erase?_none heL
        subst hl'
        subst hi0
        simp [toList]
      | some l' =>
        simp [erase?, hi, heL] at he
        cases he
        rw [toList_join, ihl i l' hl heL, toList,
          List.eraseIdx_append_of_lt_length (by rw [← card_len l hl]; exact hi)]
    · cases heR : r.erase? (i - l.card) with
      | none =>
        simp [erase?, hi, heR] at he
        cases he
        obtain ⟨a, hr', hi0⟩ := erase?_none heR
        subst hr'
        have hiEq : i = l.card :=
          Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hi0) (Nat.le_of_not_lt hi)
        rw [toList, toList]
        rw [List.eraseIdx_append_of_length_le (by rw [← card_len l hl, hiEq]; exact Nat.le_refl _)]
        simp [card_len l hl, hiEq, List.eraseIdx_zero]
      | some r' =>
        simp [erase?, hi, heR] at he
        cases he
        rw [toList_join, ihr (i - l.card) r' hr heR, toList,
          List.eraseIdx_append_of_length_le (by rw [← card_len l hl]; exact Nat.le_of_not_lt hi),
          card_len l hl]

theorem toList_pushTree (t : PTree α) (a : α) :
    (t.pushTree a).toList = t.toList ++ [a] := by
  simp [pushTree, toList_join, toList]

theorem inv_pushTree (t : PTree α) (a : α) (h : Inv t) : Inv (t.pushTree a) :=
  inv_join _ _ h (by simp [Inv])

end PTree

structure Seq (α : Type) where
  tree : Option (PTree α)

namespace Seq

def empty : Seq α :=
  { tree := none }

def card (s : Seq α) : Nat :=
  match s.tree with
  | none => 0
  | some t => t.card

def toList (s : Seq α) : List α :=
  match s.tree with
  | none => []
  | some t => t.toList

def height (s : Seq α) : Nat :=
  match s.tree with
  | none => 0
  | some t => t.height

def get? (s : Seq α) (i : Nat) : Option α :=
  match s.tree with
  | none => none
  | some t => t.get? i

def set (s : Seq α) (i : Nat) (a : α) : Seq α :=
  match s.tree with
  | none => s
  | some t => if _ : i < t.card then { tree := some (t.set i a) } else s

def push (s : Seq α) (a : α) : Seq α :=
  match s.tree with
  | none => { tree := some (.leaf a) }
  | some t => { tree := some (t.pushTree a) }

def erase (s : Seq α) (i : Nat) : Seq α :=
  match s.tree with
  | none => s
  | some t =>
    if _ : i < t.card then
      match t.erase? i with
      | none => empty
      | some t' => { tree := some t' }
    else
      s

def ofList (xs : List α) : Seq α :=
  xs.foldl push empty

/-- Every stored count is the number of leaves under that node. -/
def Inv (s : Seq α) : Prop :=
  match s.tree with
  | none => True
  | some t => t.Inv

theorem empty_inv : (empty : Seq α).Inv := by
  simp [Inv, empty]

private theorem some_inv {t : PTree α} (h : Inv ({ tree := some t } : Seq α)) : t.Inv := by
  simpa [Inv] using h

theorem card_len (s : Seq α) (h : s.Inv) : s.card = s.toList.length := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [card, toList]
    | some t =>
      exact PTree.card_len t (some_inv h)

theorem get?_eq (s : Seq α) (i : Nat) (h : s.Inv) : s.get? i = s.toList[i]? := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [get?, toList]
    | some t =>
      exact PTree.get?_eq t i (some_inv h)

theorem card_set (s : Seq α) (i : Nat) (a : α) : (s.set i a).card = s.card := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [set]
    | some t =>
      by_cases hi : i < t.card
      · simp [set, hi, card, PTree.card_set]
      · simp [set, hi]

theorem lt_card_of_get? (s : Seq α) (i : Nat) {a : α} (h : s.Inv) (hg : s.get? i = some a) :
    i < s.card := by
  rw [get?_eq s i h] at hg
  rw [card_len s h]
  exact (List.getElem?_eq_some_iff.mp hg).1

theorem set_of_card_le (s : Seq α) (i : Nat) (a : α) (hi : s.card ≤ i) : s.set i a = s := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [set]
    | some t =>
      have hlt : ¬ i < t.card := by simpa [card] using Nat.not_lt_of_ge hi
      simp [set, hlt]

theorem erase_of_card_le (s : Seq α) (i : Nat) (hi : s.card ≤ i) : s.erase i = s := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [erase]
    | some t =>
      have hlt : ¬ i < t.card := by simpa [card] using Nat.not_lt_of_ge hi
      simp [erase, hlt]

theorem inv_set (s : Seq α) (i : Nat) (a : α) (h : s.Inv) : (s.set i a).Inv := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simpa [set] using h
    | some t =>
      by_cases hi : i < t.card
      · simpa [set, hi, Inv] using PTree.inv_set t i a (some_inv h)
      · simpa [set, hi] using h

theorem toList_set (s : Seq α) (i : Nat) (a : α) (h : s.Inv) :
    (s.set i a).toList = s.toList.set i a := by
  cases s with
  | mk tree =>
    cases tree with
    | none =>
      have hle : ([] : List α).length ≤ i := by simp
      simp [set, toList, List.set_eq_of_length_le hle]
    | some t =>
      by_cases hi : i < t.card
      · simp [set, hi, toList, PTree.toList_set t i a (some_inv h)]
      · have hlen : t.toList.length ≤ i := by
          rw [← PTree.card_len t (some_inv h)]
          exact Nat.le_of_not_lt hi
        simp [set, hi, toList, List.set_eq_of_length_le hlen]

theorem get?_set_self (s : Seq α) (i : Nat) (a b : α) (h : s.get? i = some b)
    (hi : i < s.card) : (s.set i a).get? i = some a := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [card] at hi
    | some t =>
      simp [get?, card] at h hi
      simp [set, hi, get?]
      exact PTree.get?_set_self t i a b h

theorem get?_set_ne (s : Seq α) (i j : Nat) (a : α) (hne : i ≠ j) :
    (s.set j a).get? i = s.get? i := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [set]
    | some t =>
      by_cases hj : j < t.card
      · simp [set, get?, hj, PTree.get?_set_ne t i j a hne]
      · simp [set, hj]

theorem set_same (s : Seq α) (i : Nat) (a : α) (h : s.get? i = some a) (hi : i < s.card) :
    s.set i a = s := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [card] at hi
    | some t =>
      simp [get?, card] at h hi
      simp [set, hi, PTree.set_same t i a h]

theorem inv_push (s : Seq α) (a : α) (h : s.Inv) : (s.push a).Inv := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [push, Inv, PTree.Inv]
    | some t => simpa [push, Inv] using PTree.inv_pushTree t a (some_inv h)

theorem toList_push (s : Seq α) (a : α) (h : s.Inv) :
    (s.push a).toList = s.toList ++ [a] := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simp [push, toList, PTree.toList]
    | some t => simpa [push, toList] using PTree.toList_pushTree t a

theorem get?_push_lt (s : Seq α) (a : α) (i : Nat) (h : s.Inv) (hi : i < s.card) :
    (s.push a).get? i = s.get? i := by
  rw [get?_eq _ i (inv_push s a h), toList_push s a h, get?_eq s i h,
    List.getElem?_append_left (by rw [← card_len s h]; exact hi)]

theorem get?_push_last (s : Seq α) (a : α) (h : s.Inv) : (s.push a).get? s.card = some a := by
  rw [get?_eq _ _ (inv_push s a h), toList_push s a h, card_len s h,
    List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem inv_erase (s : Seq α) (i : Nat) (h : s.Inv) : (s.erase i).Inv := by
  cases s with
  | mk tree =>
    cases tree with
    | none => simpa [erase] using h
    | some t =>
      by_cases hi : i < t.card
      · cases he : t.erase? i with
        | none => simp [erase, hi, he, Inv, empty]
        | some t' =>
          simpa [erase, hi, he, Inv] using PTree.erase?_some_inv t i t' (some_inv h) he
      · simpa [erase, hi] using h

theorem toList_erase (s : Seq α) (i : Nat) (h : s.Inv) :
    (s.erase i).toList = s.toList.eraseIdx i := by
  cases s with
  | mk tree =>
    cases tree with
    | none =>
      have hle : ([] : List α).length ≤ i := by simp
      simp [erase, toList, List.eraseIdx_of_length_le hle]
    | some t =>
      by_cases hi : i < t.card
      · cases he : t.erase? i with
        | none =>
          obtain ⟨a, ht, hi0⟩ := PTree.erase?_none he
          subst ht
          subst hi0
          simp [erase, hi, he, toList, empty, PTree.toList, List.eraseIdx_zero]
        | some t' =>
          simp [erase, hi, he, toList, PTree.erase?_some_toList t i t' (some_inv h) he]
      · have hlen : t.toList.length ≤ i := by
          rw [← PTree.card_len t (some_inv h)]
          exact Nat.le_of_not_lt hi
        simp [erase, hi, toList, List.eraseIdx_of_length_le hlen]

theorem get?_erase_of_lt (s : Seq α) (i j : Nat) (h : s.Inv) (hij : i < j) :
    (s.erase j).get? i = s.get? i := by
  by_cases hj : j < s.card
  · rw [get?_eq _ i (inv_erase s j h), toList_erase s j h, get?_eq s i h]
    exact List.getElem?_eraseIdx_of_lt hij
  · rw [erase_of_card_le s j (Nat.le_of_not_lt hj)]

private theorem fold_inv (s : Seq α) (hs : s.Inv) (xs : List α) : (xs.foldl push s).Inv := by
  induction xs generalizing s with
  | nil => simpa using hs
  | cons a xs ih => exact ih (s.push a) (inv_push s a hs)

private theorem fold_toList (s : Seq α) (hs : s.Inv) (xs : List α) :
    (xs.foldl push s).toList = s.toList ++ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih (s.push a) (inv_push s a hs), toList_push s a hs]
    simp

theorem ofList_inv (xs : List α) : (ofList xs).Inv :=
  fold_inv empty empty_inv xs

theorem ofList_toList (xs : List α) : (ofList xs).toList = xs := by
  simpa [ofList, empty, toList] using fold_toList empty empty_inv xs

end Seq

private def balanced : PTree α → Bool
  | .leaf _ => true
  | .node n l r =>
    balanced l && balanced r && decide (n = l.card + r.card) &&
      decide (l.card ≤ PTree.delta * r.card) && decide (r.card ≤ PTree.delta * l.card)

private def sample (n : Nat) : Seq Nat :=
  Seq.ofList (List.range n)

#guard (sample 0).toList == []
#guard (sample 1).toList == [0]
#guard (sample 7).toList == List.range 7
#guard (sample 64).toList == List.range 64
#guard (sample 64).height ≤ 16
#guard ((sample 40).set 0 7).toList == (List.range 40).set 0 7
#guard ((sample 40).set 39 7).toList == (List.range 40).set 39 7
#guard ((sample 40).set 13 7).toList == (List.range 40).set 13 7
#guard ((sample 40).erase 0).toList == (List.range 40).eraseIdx 0
#guard ((sample 40).erase 39).toList == (List.range 40).eraseIdx 39
#guard ((sample 40).erase 13).toList == (List.range 40).eraseIdx 13
#guard (((sample 40).erase 13).erase 0).toList == ((List.range 40).eraseIdx 13).eraseIdx 0
#guard (sample 80).height ≤ 20
#guard
  match (sample 50).tree with
  | none => false
  | some t => balanced t
#guard
  let s := ((sample 60).erase 10).erase 0
  match s.tree with
  | none => false
  | some t => balanced t && s.height ≤ 20

end Web
