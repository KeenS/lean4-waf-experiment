/-
An in-memory ordered tree for index probes.

The durable image stays the snapshot of named records in `Format`. This
tree is rebuilt from tuples when a catalog is loaded. It does not replace
page frames.
-/

import Web.Persist.Algebra

namespace Web.Rel.Algebra

inductive Tree where
  | empty
  | leaf (pairs : List (List Value × List Value))
  | branch (keys : List (List Value)) (kids : List Tree)
  deriving Inhabited

def fanout : Nat := 4

mutual

def treeGet (t : Tree) (key : List Value) : Bool :=
  match t with
  | .empty => false
  | .leaf pairs => pairs.any fun p => p.1 == key
  | .branch keys kids => treeChild keys kids key
termination_by sizeOf t

def treeChild (keys : List (List Value)) (kids : List Tree) (key : List Value) : Bool :=
  match keys, kids with
  | [], [] => false
  | [], kid :: _ => treeGet kid key
  | _ :: _, [] => false
  | k :: ks, kid :: rest =>
    match cmpSlots key k with
    | .lt => treeGet kid key
    | _ => treeChild ks rest key
termination_by sizeOf kids

end

def chunk {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  match xs with
  | [] => []
  | y :: ys =>
    if _h : n = 0 then [y :: ys]
    else (y :: ys).take n :: chunk n ((y :: ys).drop n)
termination_by xs.length
decreasing_by
  simp_wf
  exact Nat.sub_lt (Nat.zero_lt_succ ys.length) (Nat.pos_of_ne_zero _h)

def sortKeys (keys : List (List Value)) : List (List Value) :=
  let rec ins (k : List Value) : List (List Value) → List (List Value)
    | [] => [k]
    | y :: ys =>
      match cmpSlots k y with
      | .gt => y :: ins k ys
      | _ => k :: y :: ys
  keys.foldl (fun acc k => if acc.any fun old => old == k then acc else ins k acc) []

def branchOf (kids : List Tree) : Tree :=
  let seps := kids.tail.map fun
    | .leaf ((k, _) :: _) => k
    | .branch (k :: _) _ => k
    | _ => []
  .branch seps kids

/-- One tree, or a branch when several trees fit in a node. -/
def nodeOf : List Tree → Tree
  | [] => .empty
  | [t] => t
  | kids => branchOf kids

/-- One level: groups of `fanout`, the last group possibly shorter. -/
def level : List Tree → List Tree
  | [] => []
  | a :: b :: c :: d :: e :: rest => nodeOf [a, b, c, d] :: level (e :: rest)
  | kids => [nodeOf kids]

private theorem level_length : (xs : List Tree) → (level xs).length = (xs.length + 3) / 4
  | [] => by simp [level]
  | [_] => by simp [level]
  | [_, _] => by simp [level]
  | [_, _, _] => by simp [level]
  | [_, _, _, _] => by simp [level]
  | _ :: _ :: _ :: _ :: e :: rest => by
    simp [level, level_length (e :: rest)]
    omega

private theorem level_div_lt (n : Nat) (h : fanout < n) : (n + 3) / 4 < n := by
  simp [fanout] at h
  omega

def pack (kids : List Tree) : Tree :=
  match kids with
  | [] => .empty
  | [t] => t
  | a :: b :: rest =>
    if _h : (a :: b :: rest).length ≤ fanout then branchOf (a :: b :: rest)
    else pack (level (a :: b :: rest))
termination_by kids.length
decreasing_by
  simp_wf
  have hlt : fanout < (a :: b :: rest).length := Nat.lt_of_not_ge _h
  rw [level_length]
  exact level_div_lt _ hlt

/-- One leaf when the keys fit. Otherwise a branch over chunks of `fanout`. -/
def treeOf (keys : List (List Value)) : Tree :=
  let ordered := sortKeys keys
  if ordered.isEmpty then .empty
  else if ordered.length ≤ fanout then .leaf (ordered.map fun k => (k, []))
  else pack ((chunk fanout ordered).map fun part => Tree.leaf (part.map fun k => (k, [])))

mutual

def walkFan (root : Bool) (t : Tree) : List String :=
  match t with
  | .empty => []
  | .leaf pairs =>
    if !root && pairs.length > 1 && pairs.length < fanout then
      ["low fanout"]
    else []
  | .branch _ kids =>
    let here :=
      if !root && kids.length > 1 && kids.length < fanout then ["low fanout"] else []
    here ++ walkKids kids
termination_by sizeOf t

def walkKids (kids : List Tree) : List String :=
  match kids with
  | [] => []
  | kid :: rest => walkFan false kid ++ walkKids rest
termination_by sizeOf kids

end

def lowFanout (t : Tree) : List String :=
  walkFan true t

end Algebra

end Web.Rel
