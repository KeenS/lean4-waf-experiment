/-
One row, one decoded value, and a property those branches share.

`onlyOne` is the element of a singleton list. `branch` and `branchPair` are
the shared choice, so a command and `view_option` / `view_pair` are the same
term. Two separately written matches are not definitionally equal.
`holds_decode` is the same fact for a decoded `String`.
-/

namespace Web

/-- The element of a one-row list. Any other length is `none`. -/
def onlyOne {α : Type} : List α → Option α
  | [a] => some a
  | _ => none

/-- Run `go` on the element, or keep `here` when the input is absent. -/
def branch {α β δ : Type} (o : Option α) (here : β) (go : α → β)
    (miss : δ) (mark : α → δ) : β × δ :=
  match o with
  | none => (here, miss)
  | some a => (go a, mark a)

/-- Run `go` on a decoded pair, or keep `here` when the input is absent. -/
def branchPair {α β γ δ : Type} (o : Option (α × β)) (here : γ)
    (go : α → β → γ) (miss : δ) (mark : α → β → δ) : γ × δ :=
  match o with
  | none => (here, miss)
  | some (a, b) => (go a b, mark a b)

/-- The `some` branch keeps `view` when every element does, and so does the miss. -/
theorem view_option {α β δ ε : Type} (o : Option α) (here : β) (go : α → β)
    (miss : δ) (mark : α → δ) (view : β → ε)
    (h : ∀ a, view (go a) = view here) :
    view (branch o here go miss mark).1 = view here := by
  unfold branch
  cases o with
  | none => rfl
  | some a => exact h a

/-- A one-row list keeps `view` when every element does, and so does every other length. -/
theorem view_onlyOne {α β δ ε : Type} (xs : List α) (here : β) (go : α → β)
    (miss : δ) (mark : α → δ) (view : β → ε)
    (h : ∀ a, view (go a) = view here) :
    view (branch (onlyOne xs) here go miss mark).1 = view here :=
  view_option (onlyOne xs) here go miss mark view h

/-- A decoded pair keeps `view` when every pair does, and so does the miss. -/
theorem view_pair {α β γ δ ε : Type} (o : Option (α × β)) (here : γ)
    (go : α → β → γ) (miss : δ) (mark : α → β → δ) (view : γ → ε)
    (h : ∀ a b, view (go a b) = view here) :
    view (branchPair o here go miss mark).1 = view here := by
  unfold branchPair
  cases o with
  | none => rfl
  | some p =>
    match p with
    | (a, b) => exact h a b

/-- Both arms of a `Bool` choice return the same first component. -/
theorem fst_if_same {α β : Type} (c : Bool) (x : α) (a b : β) :
    (if c then (x, a) else (x, b)).1 = x := by
  cases c <;> rfl

/-- A decoded string keeps `P` when the failure keeps it and every string does. -/
theorem holds_decode {β : Type} (P : β → Prop) (keep : β) (change : String → β)
    (decoded : Option String) (hkeep : P keep) (hchange : ∀ s, P (change s)) :
    P (match decoded with | none => keep | some s => change s) := by
  cases decoded with
  | none => exact hkeep
  | some s => exact hchange s

/-- A map that leaves one element unchanged still contains that element. -/
theorem mem_map_fixed {α : Type} (rows : List α) (f : α → α) (p : α)
    (hp : p ∈ rows) (hf : f p = p) : p ∈ rows.map f := by
  have hmap : f p ∈ rows.map f := List.mem_map_of_mem (f := f) hp
  rw [hf] at hmap
  exact hmap

end Web
