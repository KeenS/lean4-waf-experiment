/-
A route is a typed path plus a handler `Params → Html`.
Literals are fixed segments. A string capture is one unreserved segment (`Seg`);
a nat capture is a decimal segment. Rendering those parameters builds an
origin-form path, and matching that path returns the same parameters, so the
HTML on that target is the handler applied to them.
A link is a value of that same path: `Link path` holds `Params` for that path,
and the anchor's `href` is the path rendered at those parameters.
`dispatch` parses a request target against an endpoint list and calls the
handler with those parameters. The handler does not read the path string.
A resource is one path. `HEAD` uses the `GET` handler. The handler
receives the state and returns the next state and one response.
`pathMiss` is true only when every filling of the second path misses the first.
`FirstMatch` is the resource `dispatchResourcesOr` runs for a method and a segment list.
-/

import Std.Data.String.ToNat
import Web.Html
import Web.Render
import Web.Http.Message
import Web.Http.Target

namespace Web

open Http

/-- One non-empty segment of unreserved characters (RFC 3986). No slash, so it stays one piece. -/
def segOkList : List Char → Bool
  | [] => false
  | c :: cs => isUnreserved c && cs.all isUnreserved

def segOk (s : String) : Bool :=
  segOkList s.toList

private theorem slash_unreserved : isUnreserved '/' = false := by
  native_decide

private theorem pct_unreserved : isUnreserved '%' = false := by
  native_decide

private theorem unreserved_ne_slash {c : Char} (h : isUnreserved c = true) : (c == '/') = false := by
  cases hbeq : c == '/' with
  | false => rfl
  | true =>
    rw [beq_iff_eq.mp hbeq] at h
    simp [slash_unreserved] at h

private theorem unreserved_ne_pct {c : Char} (h : isUnreserved c = true) : (c == '%') = false := by
  cases hbeq : c == '%' with
  | false => rfl
  | true =>
    rw [beq_iff_eq.mp hbeq] at h
    simp [pct_unreserved] at h

private theorem unreserved_bne_slash {c : Char} (h : isUnreserved c = true) : (c != '/') = true := by
  simp [bne, unreserved_ne_slash h]

private theorem isDigit_unreserved {c : Char} (h : c.isDigit = true) : isUnreserved c = true := by
  simp [isUnreserved, h]

private theorem segOk_mem {s : String} (h : segOk s = true) : ∀ c ∈ s.toList, isUnreserved c = true := by
  intro d hd
  rw [segOk] at h
  cases hs : s.toList with
  | nil => simp [hs] at hd
  | cons c cs =>
    have h' : isUnreserved c = true ∧ cs.all isUnreserved = true := by
      simpa [segOkList, hs] using h
    have hd' : d ∈ c :: cs := by simpa [hs] using hd
    simp only [List.mem_cons] at hd'
    rcases hd' with rfl | hd'
    · exact h'.1
    · exact (List.all_eq_true.mp h'.2) d hd'

private theorem segOk_nonempty {s : String} (h : segOk s = true) : s.toList ≠ [] := by
  intro hempty
  simp [segOk, segOkList, hempty] at h

private theorem segOk_bne_slash {s : String} (h : segOk s = true) :
    ∀ c ∈ s.toList, (c != '/') = true :=
  fun c hc => unreserved_bne_slash (segOk_mem h c hc)

private theorem segOk_of_digits (cs : List Char) (hne : cs ≠ [])
    (h : ∀ c ∈ cs, c.isDigit = true) : segOkList cs = true := by
  cases cs with
  | nil => exact (hne rfl).elim
  | cons c cs =>
    have hc : isUnreserved c = true := isDigit_unreserved (h c (by simp))
    have hall : cs.all isUnreserved = true := by
      rw [List.all_eq_true]
      intro d hd
      exact isDigit_unreserved (h d (List.mem_cons_of_mem _ hd))
    simp [segOkList, hc, hall]

private theorem segOk_nat (n : Nat) : segOk (Nat.repr n) = true := by
  have hlist : (Nat.repr n).toList = Nat.toDigits 10 n := Nat.toList_repr
  have hne : Nat.toDigits 10 n ≠ [] := Nat.toDigits_ne_nil
  have hdig : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true :=
    fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  rw [segOk, hlist]
  exact segOk_of_digits _ hne hdig

/-- A string parameter that is exactly one legal segment. -/
structure Seg where
  value : String
  ok : segOk value = true

/-- A path indexed by the product of its captures. Literals do not add a parameter. -/
inductive Path : Type → Type 1 where
  | root : Path Unit
  | lit : (seg : String) → segOk seg = true → Path ρ → Path ρ
  | str : (name : String) → Path ρ → Path (Seg × ρ)
  | nat : (name : String) → Path ρ → Path (Nat × ρ)

/-- Segments produced by filling `p` with `params`, in URL order. -/
def pathSegs {ρ : Type} : Path ρ → ρ → List String
  | .root, () => []
  | .lit seg _ rest, params => seg :: pathSegs rest params
  | .str _ rest, (seg, params) => seg.value :: pathSegs rest params
  | .nat _ rest, (n, params) => Nat.repr n :: pathSegs rest params

private theorem pathSegs_ok {ρ : Type} (p : Path ρ) (params : ρ) :
    ∀ s ∈ pathSegs p params, segOk s = true := by
  induction p with
  | root =>
    cases params
    simp [pathSegs]
  | lit seg hok rest ih =>
    intro s hs
    simp [pathSegs] at hs
    rcases hs with rfl | hs
    · exact hok
    · exact ih params s hs
  | str _ rest ih =>
    cases params with
    | mk seg tail =>
      intro s hs
      simp [pathSegs] at hs
      rcases hs with rfl | hs
      · exact seg.ok
      · exact ih tail s hs
  | nat _ rest ih =>
    cases params with
    | mk n tail =>
      intro s hs
      simp [pathSegs] at hs
      rcases hs with rfl | hs
      · exact segOk_nat n
      · exact ih tail s hs

private def joinTail : List String → String
  | [] => ""
  | s :: ss => "/" ++ s ++ joinTail ss

/-- `'/'` followed by the segments, separated by `'/'`. The empty list is `"/"`. -/
def joinSegs : List String → String
  | [] => "/"
  | s :: ss => "/" ++ s ++ joinTail ss

private def charsTail : List String → List Char
  | [] => []
  | s :: ss => '/' :: s.toList ++ charsTail ss

private def charsOf : List String → List Char
  | [] => ['/']
  | s :: ss => '/' :: s.toList ++ charsTail ss

private theorem slashChars : ("/").toList = ['/'] := by
  rfl

private theorem joinTail_toList : ∀ ss, (joinTail ss).toList = charsTail ss
  | [] => by simp [joinTail, charsTail]
  | s :: ss => by
    simp [joinTail, charsTail, String.toList_append, joinTail_toList ss, slashChars]

private theorem joinSegs_toList : ∀ ss, (joinSegs ss).toList = charsOf ss
  | [] => by simp [joinSegs, charsOf, slashChars]
  | s :: ss => by
    simp [joinSegs, charsOf, String.toList_append, joinTail_toList, slashChars]

private theorem segmentOk_cons_unreserved {c : Char} {cs : List Char}
    (hc : isUnreserved c = true) (hcs : segmentOk cs = true) :
    segmentOk (c :: cs) = true := by
  have hsl : (c == '/') = false := unreserved_ne_slash hc
  have hpct : (c == '%') = false := unreserved_ne_pct hc
  have ha : isPCharAtom c = true := by simp [isPCharAtom, hc]
  unfold segmentOk
  simp [hsl, hpct, ha, hcs]

private theorem segmentOk_append_unreserved (cs rest : List Char)
    (h : ∀ c ∈ cs, isUnreserved c = true) (hr : segmentOk rest = true) :
    segmentOk (cs ++ rest) = true := by
  induction cs with
  | nil => simpa using hr
  | cons c cs ih =>
    rw [List.cons_append]
    exact segmentOk_cons_unreserved (h c (by simp)) (ih (fun d hd => h d (by simp [hd])))

private theorem segmentOk_slash {cs : List Char} (h : segmentOk cs = true) :
    segmentOk ('/' :: cs) = true := by
  unfold segmentOk
  simpa using h

private theorem segmentOk_charsTail (ss : List String) (h : ∀ s ∈ ss, segOk s = true) :
    segmentOk (charsTail ss) = true := by
  induction ss with
  | nil => simp [charsTail, segmentOk]
  | cons s ss ih =>
    have hmem : ∀ c ∈ s.toList, isUnreserved c = true := segOk_mem (h s (by simp))
    have htail : ∀ t ∈ ss, segOk t = true := fun t ht => h t (by simp [ht])
    exact segmentOk_slash (segmentOk_append_unreserved s.toList (charsTail ss) hmem (ih htail))

private theorem pathOkList_charsOf (ss : List String) (h : ∀ s ∈ ss, segOk s = true) :
    pathOkList (charsOf ss) = true := by
  cases ss with
  | nil => simp [charsOf, pathOkList, segmentOk]
  | cons s ss =>
    have hmem : ∀ c ∈ s.toList, isUnreserved c = true := segOk_mem (h s (by simp))
    have htail : ∀ t ∈ ss, segOk t = true := fun t ht => h t (by simp [ht])
    simp [charsOf, pathOkList]
    exact segmentOk_append_unreserved s.toList (charsTail ss) hmem (segmentOk_charsTail ss htail)

/-- The rendered segment list is an absolute path. -/
theorem joinSegs_pathOk (ss : List String) (h : ∀ s ∈ ss, segOk s = true) :
    pathOk (joinSegs ss) = true := by
  rw [pathOk, joinSegs_toList]
  exact pathOkList_charsOf ss h

/-- Walk an absolute path. `some rev` is the current segment, stored backwards. -/
def splitGo (acc : Option (List Char)) (cs : List Char) : List String :=
  match cs with
  | [] =>
    match acc with
    | none => []
    | some rev => [String.ofList rev.reverse]
  | c :: rest =>
    if c == '/' then
      match acc with
      | none => splitGo none rest
      | some rev => String.ofList rev.reverse :: splitGo none rest
    else
      match acc with
      | none => splitGo (some [c]) rest
      | some rev => splitGo (some (c :: rev)) rest

/-- Segments of an absolute-path character list. Leading slashes are dropped. -/
def splitList (cs : List Char) : List String :=
  splitGo none cs

private theorem splitGo_none_empty : splitGo none [] = [] := by
  simp [splitGo]

private theorem splitGo_some_empty (rev : List Char) :
    splitGo (some rev) [] = [String.ofList rev.reverse] := by
  simp [splitGo]

private theorem splitGo_none_slash (cs : List Char) :
    splitGo none ('/' :: cs) = splitGo none cs := by
  simp [splitGo]

private theorem splitGo_some_slash (rev cs : List Char) :
    splitGo (some rev) ('/' :: cs) = String.ofList rev.reverse :: splitGo none cs := by
  simp [splitGo]

private theorem splitGo_none_char (c : Char) (cs : List Char) (hc : (c == '/') = false) :
    splitGo none (c :: cs) = splitGo (some [c]) cs := by
  simp [splitGo, hc]

private theorem splitGo_some_char (rev : List Char) (c : Char) (cs : List Char)
    (hc : (c == '/') = false) :
    splitGo (some rev) (c :: cs) = splitGo (some (c :: rev)) cs := by
  simp [splitGo, hc]

private theorem splitGo_acc (rev seg rest : List Char)
    (hseg : ∀ c ∈ seg, (c == '/') = false)
    (hrest : rest = [] ∨ ∃ cs, rest = '/' :: cs) :
    splitGo (some rev) (seg ++ rest) =
      String.ofList (seg.reverse ++ rev).reverse :: splitGo none rest := by
  induction seg generalizing rev with
  | nil =>
    cases hrest with
    | inl hnil => simp [hnil, splitGo_some_empty, splitGo_none_empty]
    | inr hslash =>
      obtain ⟨cs, hcs⟩ := hslash
      simp [hcs, splitGo_some_slash, splitGo_none_slash]
  | cons c seg ih =>
    have hc : (c == '/') = false := hseg c (by simp)
    have hseg' : ∀ d ∈ seg, (d == '/') = false := fun d hd => hseg d (by simp [hd])
    have ih' := ih (c :: rev) hseg'
    simp only [List.cons_append, splitGo_some_char rev c (seg ++ rest) hc, ih']
    simp [List.reverse_cons, List.append_assoc]

private theorem splitGo_seg (seg rest : List Char) (hne : seg ≠ [])
    (hseg : ∀ c ∈ seg, (c == '/') = false)
    (hrest : rest = [] ∨ ∃ cs, rest = '/' :: cs) :
    splitGo none (seg ++ rest) = String.ofList seg :: splitGo none rest := by
  cases seg with
  | nil => exact (hne rfl).elim
  | cons c seg =>
    have hc : (c == '/') = false := hseg c (by simp)
    have hseg' : ∀ d ∈ seg, (d == '/') = false := fun d hd => hseg d (by simp [hd])
    have hacc := splitGo_acc [c] seg rest hseg' hrest
    simp only [List.cons_append, splitGo_none_char c (seg ++ rest) hc, hacc]
    simp [List.reverse_cons, List.reverse_append]

private theorem segOk_ne_slash_beq {s : String} (h : segOk s = true) :
    ∀ c ∈ s.toList, (c == '/') = false := by
  intro c hc
  simpa [bne] using segOk_bne_slash h c hc

private theorem charsTail_form (ss : List String) :
    charsTail ss = [] ∨ ∃ cs, charsTail ss = '/' :: cs := by
  cases ss with
  | nil => simp [charsTail]
  | cons _ _ => simp [charsTail]

private theorem split_charsTail (ss : List String) (h : ∀ s ∈ ss, segOk s = true) :
    splitGo none (charsTail ss) = ss := by
  induction ss with
  | nil => simp [charsTail, splitGo_none_empty]
  | cons s ss ih =>
    have hs : segOk s = true := h s (by simp)
    have htail : ∀ t ∈ ss, segOk t = true := fun t ht => h t (by simp [ht])
    have hone :=
      splitGo_seg s.toList (charsTail ss) (segOk_nonempty hs) (segOk_ne_slash_beq hs)
        (charsTail_form ss)
    have hone' : splitGo none (s.toList ++ charsTail ss) = s :: splitGo none (charsTail ss) := by
      simpa [String.ofList_toList] using hone
    simp [charsTail, splitGo_none_slash, hone', ih htail]

private theorem split_charsOf (ss : List String) (h : ∀ s ∈ ss, segOk s = true) :
    splitList (charsOf ss) = ss := by
  cases ss with
  | nil => simp [splitList, charsOf, splitGo_none_slash, splitGo_none_empty]
  | cons s ss => simpa [splitList, charsOf, charsTail] using split_charsTail (s :: ss) h

/-- Segments of an absolute path. `"/"` has none. -/
def splitAbs (s : String) : List String :=
  splitList s.toList

/-- The path string for these parameters. -/
def renderPath {ρ : Type} (p : Path ρ) (params : ρ) : String :=
  joinSegs (pathSegs p params)

theorem renderPath_ok {ρ : Type} (p : Path ρ) (params : ρ) : pathOk (renderPath p params) = true :=
  joinSegs_pathOk _ (pathSegs_ok p params)

theorem split_renderPath {ρ : Type} (p : Path ρ) (params : ρ) :
    splitAbs (renderPath p params) = pathSegs p params := by
  simpa [splitAbs, renderPath, joinSegs_toList] using
    split_charsOf (pathSegs p params) (pathSegs_ok p params)

/-- Parse `segs` against `p`. The result, when present, has type `Params`. -/
def matchSegs {ρ : Type} : Path ρ → List String → Option ρ
  | .root, [] => some ()
  | .root, _ :: _ => none
  | .lit seg _ rest, s :: ss =>
    if s == seg then matchSegs rest ss else none
  | .lit _ _ _, [] => none
  | .str _ rest, s :: ss =>
    if h : segOk s = true then
      (matchSegs rest ss).map (fun tail => (⟨s, h⟩, tail))
    else
      none
  | .str _ _, [] => none
  | .nat _ rest, s :: ss =>
    match s.toNat? with
    | some n => (matchSegs rest ss).map (fun tail => (n, tail))
    | none => none
  | .nat _ _, [] => none

/-- Filling a path and matching those segments returns the same parameters. -/
theorem match_render {ρ : Type} (p : Path ρ) (params : ρ) :
    matchSegs p (pathSegs p params) = some params := by
  induction p with
  | root =>
    cases params
    simp [pathSegs, matchSegs]
  | lit _ _ _ ih =>
    simp [pathSegs, matchSegs, ih]
  | str _ rest ih =>
    cases params with
    | mk seg tail =>
      have hseg : segOk seg.value = true := seg.ok
      simp [pathSegs, matchSegs, hseg, ih]
  | nat _ rest ih =>
    cases params with
    | mk n tail =>
      simp [pathSegs, matchSegs, Nat.toNat?_repr, ih]

/-- A longer path does not match the same literal that stops at `.root`. -/
theorem match_lit_root_extra {ρ : Type} (seg : String) (ok : segOk seg = true)
    (rest : Path ρ) (params : ρ) (hextra : pathSegs rest params ≠ []) :
    matchSegs (Path.lit seg ok Path.root) (pathSegs (Path.lit seg ok rest) params) = none := by
  cases hps : pathSegs rest params with
  | nil =>
    exact (hextra hps).elim
  | cons s ss =>
    simp [pathSegs, matchSegs, hps]

/-- A longer path does not match the same literal and index that stop at `.root`. -/
theorem match_lit_nat_root_extra {ρ : Type} (seg : String) (ok : segOk seg = true)
    (name : String) (rest : Path ρ) (n : Nat) (params : ρ)
    (hextra : pathSegs rest params ≠ []) :
    matchSegs (Path.lit seg ok (Path.nat name Path.root))
      (pathSegs (Path.lit seg ok (Path.nat name rest)) (n, params)) = none := by
  cases hps : pathSegs rest params with
  | nil =>
    exact (hextra hps).elim
  | cons s ss =>
    simp [pathSegs, matchSegs, hps, Nat.toNat?_repr]

private theorem beq_comm_true {a b : String} (h : (a == b) = true) : (b == a) = true :=
  (beq_iff_eq).mpr ((beq_iff_eq).mp h).symm

private theorem beq_comm_false {a b : String} (h : (a == b) = false) : (b == a) = false :=
  (beq_eq_false_iff_ne).mpr (((beq_eq_false_iff_ne).mp h).symm)

private theorem beq_repr_false_of_toNat?_none (s : String) (n : Nat)
    (h : s.toNat? = none) : (Nat.repr n == s) = false := by
  refine (beq_eq_false_iff_ne).mpr ?_
  intro heq
  have hn : (Nat.repr n).toNat? = some n := Nat.toNat?_repr n
  rw [heq] at hn
  simp [h] at hn

/-- A parsed literal that is not its own decimal rendering is not `Nat.repr` of anything. -/
private theorem beq_repr_false_of_noncanon (s : String) (k n : Nat)
    (hparse : s.toNat? = some k) (hcan : (Nat.repr k == s) = false) :
    (Nat.repr n == s) = false := by
  refine (beq_eq_false_iff_ne).mpr ?_
  intro heq
  have hn : s.toNat? = some n := by simpa [heq] using Nat.toNat?_repr n
  have hk : n = k := by
    rw [hparse] at hn
    injection hn with hk
    exact hk.symm
  have hrepr : Nat.repr k = s := by rw [← hk, heq]
  have htrue : (Nat.repr k == s) = true := (beq_iff_eq).mpr hrepr
  simp [hcan] at htrue

/-- `true` only when every filling of `rendered` fails `matchSegs` against `pat`.
`false` does not promise a hit. A nat pattern matches any digit literal `toNat?`
accepts, including a non-canonical one such as `"05"`. A literal matches a nat
segment only when the literal is that nat's decimal rendering. -/
def pathMiss {ρ σ : Type} : Path ρ → Path σ → Bool
  | .root, .root => false
  | .root, .lit _ _ _ => true
  | .root, .str _ _ => true
  | .root, .nat _ _ => true
  | .lit _ _ _, .root => true
  | .lit a _ restA, .lit b _ restB =>
    match a == b with
    | true => pathMiss restA restB
    | false => true
  | .lit a _ restA, .nat _ restB =>
    match a.toNat? with
    | none => true
    | some k =>
      match Nat.repr k == a with
      | true => pathMiss restA restB
      | false => true
  | .lit _ _ restA, .str _ restB => pathMiss restA restB
  | .str _ _, .root => true
  | .str _ restA, .lit _ _ restB => pathMiss restA restB
  | .str _ restA, .str _ restB => pathMiss restA restB
  | .str _ restA, .nat _ restB => pathMiss restA restB
  | .nat _ _, .root => true
  | .nat _ restA, .lit b _ restB =>
    match b.toNat? with
    | none => true
    | some _ => pathMiss restA restB
  | .nat _ restA, .str _ restB => pathMiss restA restB
  | .nat _ restA, .nat _ restB => pathMiss restA restB

/-- A `pathMiss` of `true` is a miss for every parameter of the rendered path. -/
theorem matchSegs_pathMiss {σ : Type} (q : Path σ) :
    ∀ {ρ : Type} (p : Path ρ) (params : σ),
      pathMiss p q = true → matchSegs p (pathSegs q params) = none := by
  induction q with
  | root =>
    intro ρ p params h
    cases params
    cases p with
    | root => simp [pathMiss] at h
    | lit _ _ _ => simp [pathSegs, matchSegs]
    | str _ _ => simp [pathSegs, matchSegs]
    | nat _ _ => simp [pathSegs, matchSegs]
  | lit seg ok rest ih =>
    intro ρ p params h
    cases p with
    | root => simp [pathSegs, matchSegs]
    | lit a _ restA =>
      cases hbeq : a == seg with
      | true =>
        have htail : pathMiss restA rest = true := by
          unfold pathMiss at h
          simpa [hbeq] using h
        have hsym : (seg == a) = true := beq_comm_true hbeq
        simp [pathSegs, matchSegs, hsym, ih restA params htail]
      | false =>
        have hsym : (seg == a) = false := beq_comm_false hbeq
        simp [pathSegs, matchSegs, hsym]
    | str _ restA =>
      have htail : pathMiss restA rest = true := by
        unfold pathMiss at h
        exact h
      simp [pathSegs, matchSegs, ok, ih restA params htail]
    | nat _ restA =>
      cases hnat : seg.toNat? with
      | none => simp [pathSegs, matchSegs, hnat]
      | some _ =>
        have htail : pathMiss restA rest = true := by
          unfold pathMiss at h
          simpa [hnat] using h
        simp [pathSegs, matchSegs, hnat, ih restA params htail]
  | str _ rest ih =>
    intro ρ p params h
    cases params with
    | mk seg tail =>
      cases p with
      | root => simp [pathSegs, matchSegs]
      | lit a _ restA =>
        have htail : pathMiss restA rest = true := by
          unfold pathMiss at h
          exact h
        cases hbeq : seg.value == a with
        | true => simp [pathSegs, matchSegs, hbeq, ih restA tail htail]
        | false => simp [pathSegs, matchSegs, hbeq]
      | str _ restA =>
        have htail : pathMiss restA rest = true := by
          unfold pathMiss at h
          exact h
        have hok : segOk seg.value = true := seg.ok
        simp [pathSegs, matchSegs, hok, ih restA tail htail]
      | nat _ restA =>
        have htail : pathMiss restA rest = true := by
          unfold pathMiss at h
          exact h
        cases hnat : seg.value.toNat? with
        | none => simp [pathSegs, matchSegs, hnat]
        | some _ => simp [pathSegs, matchSegs, hnat, ih restA tail htail]
  | nat _ rest ih =>
    intro ρ p params h
    cases params with
    | mk n tail =>
      cases p with
      | root => simp [pathSegs, matchSegs]
      | lit a _ restA =>
        cases hparse : a.toNat? with
        | none =>
          simp [pathSegs, matchSegs, beq_repr_false_of_toNat?_none a n hparse]
        | some k =>
          cases hcan : Nat.repr k == a with
          | false =>
            simp [pathSegs, matchSegs, beq_repr_false_of_noncanon a k n hparse hcan]
          | true =>
            have htail : pathMiss restA rest = true := by
              unfold pathMiss at h
              simpa [hparse, hcan] using h
            cases hhead : Nat.repr n == a with
            | true => simp [pathSegs, matchSegs, hhead, ih restA tail htail]
            | false => simp [pathSegs, matchSegs, hhead]
      | str _ restA =>
        have htail : pathMiss restA rest = true := by
          unfold pathMiss at h
          exact h
        have hok : segOk (Nat.repr n) = true := segOk_nat n
        simp [pathSegs, matchSegs, hok, ih restA tail htail]
      | nat _ restA =>
        have htail : pathMiss restA rest = true := by
          unfold pathMiss at h
          exact h
        simp [pathSegs, matchSegs, Nat.toNat?_repr, ih restA tail htail]

#guard pathMiss (Path.lit "tags" (by native_decide) Path.root) (Path.nat "i" Path.root) == true
#guard pathMiss (Path.lit "0" (by native_decide) Path.root) (Path.nat "i" Path.root) == false
#guard pathMiss (Path.lit "05" (by native_decide) Path.root) (Path.nat "i" Path.root) == true
#guard pathMiss (Path.nat "i" Path.root) (Path.lit "tags" (by native_decide) Path.root) == true
#guard pathMiss (Path.nat "i" Path.root) (Path.lit "05" (by native_decide) Path.root) == false
#guard pathMiss (Path.nat "i" (Path.lit "tags" (by native_decide) Path.root))
    (Path.nat "j" Path.root) == true
#guard pathMiss (Path.lit "api" (by native_decide) (Path.lit "todos" (by native_decide) Path.root))
    (Path.lit "api" (by native_decide) (Path.lit "private" (by native_decide) Path.root)) == true
#guard matchSegs (Path.nat "i" Path.root)
    (pathSegs (Path.lit "05" (by native_decide) Path.root) ()) == some (5, ())
#guard matchSegs (Path.lit "05" (by native_decide) Path.root)
    (pathSegs (Path.nat "i" Path.root) (5, ())) == none

/-- A link is one value of a path. The path is the route that exists; `params` has
that path's type, so a missing route or the wrong arguments is a different type. -/
structure Link {Params : Type} (path : Path Params) where
  params : Params

namespace Link

/-- Origin-form target for this link. The query is absent. -/
def target (l : Link path) : Http.Target where
  path := renderPath path l.params
  path_ok := renderPath_ok path l.params
  query := none
  query_ok := rfl

def href (l : Link path) : String :=
  l.target.path

/-- An anchor whose `href` is this link, not a free URL string. -/
def anchor (l : Link path) (label : String) : Html :=
  .el .a [⟨"href", l.href⟩] [.text label]

theorem href_eq (l : Link path) : l.href = renderPath path l.params := by
  simp [href, target]

end Link

/-- A route is a typed path plus `Params → Html`.
`of` expects a handler of exactly that type, so a different arity or parameter type does not compile. -/
structure Route (Params : Type) : Type 1 where
  path : Path Params
  handler : Params → Html

namespace Route

def of {Params : Type} (path : Path Params) (handler : Params → Html) : Route Params where
  path := path
  handler := handler

/-- Origin-form target for `params` on this route. The query is absent. -/
def target (r : Route Params) (params : Params) : Http.Target where
  path := renderPath r.path params
  path_ok := renderPath_ok r.path params
  query := none
  query_ok := rfl

/-- HTML for a target whose path matches, or `none` when it does not. -/
def handle (r : Route Params) (t : Http.Target) : Option Html :=
  (matchSegs r.path (splitAbs t.path)).map r.handler

/-- The rendered target is answered by `handler` at the parameters that built it. -/
theorem handle_target (r : Route Params) (params : Params) :
    r.handle (r.target params) = some (r.handler params) := by
  simp [handle, target, split_renderPath, match_render]

/-- A link to this route. `params` must be this path's parameter type. -/
def link (r : Route Params) (params : Params) : Link r.path where
  params := params

/-- Following a link of this route's path runs `handler` at the link's parameters. -/
theorem handle_link (r : Route Params) (l : Link r.path) :
    r.handle l.target = some (r.handler l.params) := by
  simp [handle, Link.target, split_renderPath, match_render]

theorem link_handle (r : Route Params) (params : Params) :
    r.handle (r.link params).target = some (r.handler params) := by
  simpa [link] using r.handle_link ⟨params⟩

end Route

private def about : Route Unit where
  path := .lit "about" (by native_decide) .root
  handler := fun _ => .el .h1 [] [.text "About"]

private def userPost : Route (Seg × Nat × Unit) where
  path := .lit "users" (by native_decide) (.str "name" (.nat "id" .root))
  handler := fun (name, id, _) => .el .p [] [.text (name.value ++ Nat.repr id)]

private def ada : Seg × Nat × Unit := (⟨"ada", by native_decide⟩, 2, ())

#guard renderPath userPost.path ada == "/users/ada/2"
#guard (userPost.target ada).path == "/users/ada/2"
#guard userPost.handle (userPost.target ada) == some (userPost.handler ada)
#guard about.handle (about.target ()) == some (about.handler ())
#guard (userPost.link ada).href == "/users/ada/2"
#guard userPost.handle (userPost.link ada).target == some (userPost.handler ada)
#guard render ((userPost.link ada).anchor "Ada") == "<a href=\"/users/ada/2\">Ada</a>"
#guard render ((about.link ()).anchor "About") == "<a href=\"/about\">About</a>"
#guard
  match Http.Target.of? "/nope" none with
  | some t => about.handle t == none
  | none => false

#guard (Route.of userPost.path userPost.handler).handle (userPost.target ada) ==
  some (userPost.handler ada)

-- A `Seg` handler is not a `Nat` capture.
/--
error: Application type mismatch: The argument
  fun x => Html.text "no"
has type
  Seg → Html
but is expected to have type
  Nat × Unit → Html
in the application
  Route.of (Path.nat "id" Path.root) fun x => Html.text "no"
-/
#guard_msgs in
example : Route (Nat × Unit) :=
  Route.of (.nat "id" .root) (fun (_ : Seg) => .text "no")

-- One capture is not the two captures on this path.
/--
error: Application type mismatch: The argument
  fun x => Html.text "no"
has type
  Seg → Html
but is expected to have type
  Seg × Nat × Unit → Html
in the application
  Route.of userPost.path fun x => Html.text "no"
-/
#guard_msgs in
example : Route (Seg × Nat × Unit) :=
  Route.of userPost.path (fun (_ : Seg) => .text "no")

-- Two curried arguments are not the one parameter bundle.
/--
error: Application type mismatch: The argument
  fun x x_1 => Html.text "no"
has type
  Seg → Nat → Html
but is expected to have type
  Seg × Nat × Unit → Html
in the application
  Route.of userPost.path fun x x_1 => Html.text "no"
-/
#guard_msgs in
example : Route (Seg × Nat × Unit) :=
  Route.of userPost.path (fun (_ : Seg) (_ : Nat) => Html.text "no")

/-- One endpoint. `handle` receives the parameters `dispatch` parsed from the path. -/
structure Endpoint (S : Type) (Params : Type) where
  method : Method
  path : Path Params
  handle : Params → Request → S → S × Response

/-- Endpoints tried in order. Each one may have a different parameter type. -/
inductive Endpoints (S : Type) where
  | nil : Endpoints S
  | cons {Params : Type} : Endpoint S Params → Endpoints S → Endpoints S

/-- A request for `method` whose target is `path` rendered at `params`. -/
def onPath {Params : Type} (method : Method) (path : Path Params) (params : Params)
    (body : ByteArray) : Request where
  method := method
  target := {
    path := renderPath path params
    path_ok := renderPath_ok path params
    query := none
    query_ok := rfl
  }
  headers := []
  body := body

theorem onPath_method {Params : Type} (method : Method) (path : Path Params)
    (params : Params) (body : ByteArray) :
    (onPath method path params body).method = method := rfl

theorem onPath_body {Params : Type} (method : Method) (path : Path Params)
    (params : Params) (body : ByteArray) :
    (onPath method path params body).body = body := rfl

/-- Rendering `params` and matching that target returns `params`. -/
theorem onPath_match {Params : Type} (path : Path Params) (params : Params)
    (method : Method) (body : ByteArray) :
    matchSegs path (splitAbs (onPath method path params body).target.path) = some params := by
  simp [onPath, split_renderPath, match_render]

/-- A path that misses `long`'s segments misses the request that renders `long`. -/
theorem onPath_miss {ρ σ : Type} (short : Path ρ) (long : Path σ) (params : σ)
    (method : Method) (body : ByteArray)
    (h : matchSegs short (pathSegs long params) = none) :
    matchSegs short (splitAbs (onPath method long params body).target.path) = none := by
  simp [onPath, split_renderPath, h]

/-- Filling `q` at `params` misses `p`. -/
theorem segsMiss {ρ σ : Type} (p : Path ρ) (q : Path σ) (params : σ)
    (h : pathMiss p q = true) :
    matchSegs p (pathSegs q params) = none :=
  matchSegs_pathMiss q p params h

/-- A request that renders `q` misses `p`. -/
theorem onPath_segsMiss {ρ σ : Type} (p : Path ρ) (q : Path σ) (params : σ)
    (method : Method) (body : ByteArray) (h : pathMiss p q = true) :
    matchSegs p (splitAbs (onPath method q params body).target.path) = none :=
  onPath_miss p q params method body (segsMiss p q params h)

/-- The first endpoint whose method and path match. The handler sees `Params`, not the path string. -/
def dispatch {S : Type} : Endpoints S → Request → S → Option (S × Response)
  | .nil, _, _ => none
  | .cons ep rest, req, s =>
    if req.method == ep.method then
      match matchSegs ep.path (splitAbs req.target.path) with
      | some params => some (ep.handle params req s)
      | none => dispatch rest req s
    else
      dispatch rest req s

/-- `dispatch`, or `fallback` when no endpoint matches. -/
def dispatchOr {S : Type} (eps : Endpoints S) (fallback : Request → S → S × Response)
    (req : Request) (s : S) : S × Response :=
  match dispatch eps req s with
  | some step => step
  | none => fallback req s

theorem beq_method_rfl (m : Method) : (m == m) = true := by
  cases m <;> rfl

theorem beq_method_ne {a b : Method} (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

theorem dispatch_skip {S : Type} {Params : Type} (ep : Endpoint S Params) (rest : Endpoints S)
    (req : Request) (s : S) (hm : req.method ≠ ep.method) :
    dispatch (.cons ep rest) req s = dispatch rest req s := by
  simp [dispatch, beq_method_ne hm]

/-- Rendering `params` and parsing that target returns those same parameters to `handle`. -/
theorem dispatch_at {S : Type} {Params : Type} (ep : Endpoint S Params) (rest : Endpoints S)
    (params : Params) (body : ByteArray) (s : S) :
    dispatch (.cons ep rest) (onPath ep.method ep.path params body) s =
      some (ep.handle params (onPath ep.method ep.path params body) s) := by
  simp [dispatch, onPath, beq_method_rfl, split_renderPath, match_render]

theorem dispatchOr_hit {S : Type} (eps : Endpoints S) (fallback : Request → S → S × Response)
    (req : Request) (s : S) (step : S × Response) (h : dispatch eps req s = some step) :
    dispatchOr eps fallback req s = step := by
  simp [dispatchOr, h]


/-- A handler sees the parsed parameters and the state, not the path string. -/
abbrev Act (S : Type) (Params : Type) :=
  Params → Request → S → S × Response

/-- One path. `HEAD` uses `get`. A missing verb does not match. -/
structure Resource (S : Type) (Params : Type) where
  path : Path Params
  get : Option (Act S Params) := none
  post : Option (Act S Params) := none
  put : Option (Act S Params) := none
  delete : Option (Act S Params) := none

/-- The handler for `m`. `HEAD` is `get`. -/
def Resource.act {S : Type} {Params : Type} (r : Resource S Params) :
    Method → Option (Act S Params)
  | .get => r.get
  | .head => r.get
  | .post => r.post
  | .put => r.put
  | .delete => r.delete

theorem Resource.act_get {S : Type} {Params : Type} (r : Resource S Params)
    (act : Act S Params) (hg : r.get = some act) {m : Method}
    (hm : m = .get ∨ m = .head) : r.act m = some act := by
  cases hm with
  | inl h => simp [h, Resource.act, hg]
  | inr h => simp [h, Resource.act, hg]

theorem Resource.act_get_none {S : Type} {Params : Type} (r : Resource S Params)
    (hg : r.get = none) {m : Method} (hm : m = .get ∨ m = .head) : r.act m = none := by
  cases hm with
  | inl h => simp [h, Resource.act, hg]
  | inr h => simp [h, Resource.act, hg]

theorem Resource.act_post {S : Type} {Params : Type} (r : Resource S Params)
    (act : Act S Params) (hp : r.post = some act) {m : Method} (hm : m = .post) :
    r.act m = some act := by
  simp [hm, Resource.act, hp]

theorem Resource.act_post_none {S : Type} {Params : Type} (r : Resource S Params)
    (hp : r.post = none) {m : Method} (hm : m = .post) : r.act m = none := by
  simp [hm, Resource.act, hp]

theorem Resource.act_put {S : Type} {Params : Type} (r : Resource S Params)
    (act : Act S Params) (hp : r.put = some act) {m : Method} (hm : m = .put) :
    r.act m = some act := by
  simp [hm, Resource.act, hp]

theorem Resource.act_put_none {S : Type} {Params : Type} (r : Resource S Params)
    (hp : r.put = none) {m : Method} (hm : m = .put) : r.act m = none := by
  simp [hm, Resource.act, hp]

theorem Resource.act_delete {S : Type} {Params : Type} (r : Resource S Params)
    (act : Act S Params) (hd : r.delete = some act) {m : Method} (hm : m = .delete) :
    r.act m = some act := by
  simp [hm, Resource.act, hd]

theorem Resource.act_delete_none {S : Type} {Params : Type} (r : Resource S Params)
    (hd : r.delete = none) {m : Method} (hm : m = .delete) : r.act m = none := by
  simp [hm, Resource.act, hd]

/-- Resources tried in order. Each one may have a different parameter type. -/
inductive Resources (S : Type) where
  | nil : Resources S
  | cons {Params : Type} : Resource S Params → Resources S → Resources S

/-- The first resource whose verb is present and whose path matches. -/
def dispatchResources {S : Type} :
    Resources S → Request → S → Option (S × Response)
  | .nil, _, _ => none
  | .cons r rest, req, s =>
    match r.act req.method with
    | none => dispatchResources rest req s
    | some act =>
      match matchSegs r.path (splitAbs req.target.path) with
      | none => dispatchResources rest req s
      | some params => some (act params req s)

/-- `dispatchResources`, or `fallback` when no resource matches. -/
def dispatchResourcesOr {S : Type} (rs : Resources S)
    (fallback : Request → S → S × Response) (req : Request) (s : S) : S × Response :=
  match dispatchResources rs req s with
  | some step => step
  | none => fallback req s

theorem dispatchResources_nil {S : Type} (req : Request) (s : S) :
    dispatchResources (.nil : Resources S) req s = none := rfl

theorem dispatchResources_skip_verb {S : Type} {Params : Type}
    (r : Resource S Params) (rest : Resources S) (req : Request) (s : S)
    (hv : r.act req.method = none) :
    dispatchResources (.cons r rest) req s = dispatchResources rest req s := by
  rw [dispatchResources.eq_2, hv]

theorem dispatchResources_skip_path {S : Type} {Params : Type}
    (r : Resource S Params) (rest : Resources S) (req : Request) (s : S)
    (act : Act S Params) (hv : r.act req.method = some act)
    (hp : matchSegs r.path (splitAbs req.target.path) = none) :
    dispatchResources (.cons r rest) req s = dispatchResources rest req s := by
  rw [dispatchResources.eq_2, hv, hp]

theorem dispatchResources_hit {S : Type} {Params : Type}
    (r : Resource S Params) (rest : Resources S) (req : Request) (s : S)
    (params : Params) (act : Act S Params) (hv : r.act req.method = some act)
    (hp : matchSegs r.path (splitAbs req.target.path) = some params) :
    dispatchResources (.cons r rest) req s = some (act params req s) := by
  rw [dispatchResources.eq_2, hv, hp]

theorem dispatchResourcesOr_hit {S : Type} (rs : Resources S)
    (fallback : Request → S → S × Response) (req : Request) (s : S)
    (step : S × Response) (h : dispatchResources rs req s = some step) :
    dispatchResourcesOr rs fallback req s = step := by
  simp [dispatchResourcesOr, h]

theorem dispatchResourcesOr_miss {S : Type} (rs : Resources S)
    (fallback : Request → S → S × Response) (req : Request) (s : S)
    (h : dispatchResources rs req s = none) :
    dispatchResourcesOr rs fallback req s = fallback req s := by
  simp [dispatchResourcesOr, h]

theorem dispatchResourcesOr_skip_verb {S : Type} {Params : Type}
    (r : Resource S Params) (rest : Resources S)
    (fallback : Request → S → S × Response) (req : Request) (s : S)
    (hv : r.act req.method = none) :
    dispatchResourcesOr (.cons r rest) fallback req s =
      dispatchResourcesOr rest fallback req s := by
  simp [dispatchResourcesOr, dispatchResources_skip_verb r rest req s hv]

theorem dispatchResourcesOr_skip_path {S : Type} {Params : Type}
    (r : Resource S Params) (rest : Resources S)
    (fallback : Request → S → S × Response) (req : Request) (s : S)
    (act : Act S Params) (hv : r.act req.method = some act)
    (hp : matchSegs r.path (splitAbs req.target.path) = none) :
    dispatchResourcesOr (.cons r rest) fallback req s =
      dispatchResourcesOr rest fallback req s := by
  simp [dispatchResourcesOr, dispatchResources_skip_path r rest req s act hv hp]

theorem dispatchResourcesOr_first {S : Type} {Params : Type}
    (r : Resource S Params) (rest : Resources S)
    (fallback : Request → S → S × Response) (req : Request) (s : S)
    (params : Params) (act : Act S Params) (hv : r.act req.method = some act)
    (hp : matchSegs r.path (splitAbs req.target.path) = some params) :
    dispatchResourcesOr (.cons r rest) fallback req s = act params req s := by
  simp [dispatchResourcesOr, dispatchResources_hit r rest req s params act hv hp]

/-- Rendering `params` and requesting that path runs `act` on the state. -/
theorem dispatchResources_at {S : Type} {Params : Type}
    (r : Resource S Params) (rest : Resources S)
    (method : Method) (act : Act S Params) (params : Params)
    (body : ByteArray) (s : S) (hv : r.act method = some act) :
    dispatchResources (.cons r rest) (onPath method r.path params body) s =
      some (act params (onPath method r.path params body) s) := by
  exact dispatchResources_hit r rest (onPath method r.path params body) s params act hv
    (by simp [onPath, split_renderPath, match_render])

theorem resourceOr_verb {S : Type} {Params : Type}
    {r : Resource S Params} {rest : Resources S}
    {fallback : Request → S → S × Response} {req : Request} {s : S}
    (hv : r.act req.method = none) :
    dispatchResourcesOr (.cons r rest) fallback req s =
      dispatchResourcesOr rest fallback req s :=
  dispatchResourcesOr_skip_verb r rest fallback req s hv

theorem resourceOr_path {S : Type} {Params : Type}
    {r : Resource S Params} {rest : Resources S}
    {fallback : Request → S → S × Response} {req : Request} {s : S} {act : Act S Params}
    (hv : r.act req.method = some act)
    (hp : matchSegs r.path (splitAbs req.target.path) = none) :
    dispatchResourcesOr (.cons r rest) fallback req s =
      dispatchResourcesOr rest fallback req s :=
  dispatchResourcesOr_skip_path r rest fallback req s act hv hp

theorem resourceOr_hit {S : Type} {Params : Type}
    {r : Resource S Params} {rest : Resources S}
    {fallback : Request → S → S × Response} {req : Request} {s : S}
    {params : Params} {act : Act S Params}
    (hv : r.act req.method = some act)
    (hp : matchSegs r.path (splitAbs req.target.path) = some params) :
    dispatchResourcesOr (.cons r rest) fallback req s = act params req s :=
  dispatchResourcesOr_first r rest fallback req s params act hv hp

theorem resourceOr_nil {S : Type} {fallback : Request → S → S × Response}
    {req : Request} {s : S} :
    dispatchResourcesOr (.nil : Resources S) fallback req s = fallback req s :=
  dispatchResourcesOr_miss .nil fallback req s (dispatchResources_nil req s)

/-- Rendering `params` runs the first resource's handler for `method`. -/
theorem dispatchResourcesOr_at {S : Type} {Params : Type}
    {r : Resource S Params} {rest : Resources S}
    {fallback : Request → S → S × Response}
    {method : Method} {act : Act S Params} {params : Params} {body : ByteArray} {s : S}
    (hv : r.act method = some act) :
    dispatchResourcesOr (.cons r rest) fallback (onPath method r.path params body) s =
      act params (onPath method r.path params body) s :=
  resourceOr_hit (req := onPath method r.path params body) hv
    (onPath_match r.path params method body)

/-- The first resource has no handler for `method`, so rendering the second path runs its handler. -/
theorem dispatchResourcesOr_after_verb {S : Type} {P1 P2 : Type}
    {r1 : Resource S P1} {r2 : Resource S P2} {rest : Resources S}
    {fallback : Request → S → S × Response}
    {method : Method} {act : Act S P2} {params : P2} {body : ByteArray} {s : S}
    (hv1 : r1.act method = none) (hv2 : r2.act method = some act) :
    dispatchResourcesOr (.cons r1 (.cons r2 rest)) fallback
        (onPath method r2.path params body) s =
      act params (onPath method r2.path params body) s := by
  rw [resourceOr_verb (req := onPath method r2.path params body) hv1]
  exact dispatchResourcesOr_at (r := r2) (rest := rest) hv2

/-- The first resource has the verb, but rendering the second path misses it. -/
theorem dispatchResourcesOr_at_next {S : Type} {P1 P2 : Type}
    {r1 : Resource S P1} {r2 : Resource S P2} {rest : Resources S}
    {fallback : Request → S → S × Response}
    {method : Method} {act1 : Act S P1} {act2 : Act S P2}
    {params : P2} {body : ByteArray} {s : S}
    (hv1 : r1.act method = some act1)
    (hmiss : matchSegs r1.path (pathSegs r2.path params) = none)
    (hv2 : r2.act method = some act2) :
    dispatchResourcesOr (.cons r1 (.cons r2 rest)) fallback
        (onPath method r2.path params body) s =
      act2 params (onPath method r2.path params body) s := by
  rw [resourceOr_path (req := onPath method r2.path params body) hv1
      (onPath_miss r1.path r2.path params method body hmiss)]
  exact dispatchResourcesOr_at (r := r2) (rest := rest) hv2

/-- First path misses, the middle verb is absent, and the third path is the one rendered. -/
theorem dispatchResourcesOr_at_third {S : Type} {P1 P2 P3 : Type}
    {r1 : Resource S P1} {r2 : Resource S P2} {r3 : Resource S P3}
    {rest : Resources S} {fallback : Request → S → S × Response}
    {method : Method} {act1 : Act S P1} {act3 : Act S P3}
    {params : P3} {body : ByteArray} {s : S}
    (hv1 : r1.act method = some act1)
    (hmiss : matchSegs r1.path (pathSegs r3.path params) = none)
    (hv2 : r2.act method = none)
    (hv3 : r3.act method = some act3) :
    dispatchResourcesOr (.cons r1 (.cons r2 (.cons r3 rest))) fallback
        (onPath method r3.path params body) s =
      act3 params (onPath method r3.path params body) s := by
  rw [resourceOr_path (req := onPath method r3.path params body) hv1
      (onPath_miss r1.path r3.path params method body hmiss)]
  rw [resourceOr_verb (req := onPath method r3.path params body) hv2]
  exact dispatchResourcesOr_at (r := r3) (rest := rest) hv3

/-- Two earlier paths miss the rendered third path. -/
theorem dispatchResourcesOr_at_third_path {S : Type} {P1 P2 P3 : Type}
    {r1 : Resource S P1} {r2 : Resource S P2} {r3 : Resource S P3}
    {rest : Resources S} {fallback : Request → S → S × Response}
    {method : Method} {act1 : Act S P1} {act2 : Act S P2} {act3 : Act S P3}
    {params : P3} {body : ByteArray} {s : S}
    (hv1 : r1.act method = some act1)
    (hmiss1 : matchSegs r1.path (pathSegs r3.path params) = none)
    (hv2 : r2.act method = some act2)
    (hmiss2 : matchSegs r2.path (pathSegs r3.path params) = none)
    (hv3 : r3.act method = some act3) :
    dispatchResourcesOr (.cons r1 (.cons r2 (.cons r3 rest))) fallback
        (onPath method r3.path params body) s =
      act3 params (onPath method r3.path params body) s := by
  rw [resourceOr_path (req := onPath method r3.path params body) hv1
      (onPath_miss r1.path r3.path params method body hmiss1)]
  rw [resourceOr_path (req := onPath method r3.path params body) hv2
      (onPath_miss r2.path r3.path params method body hmiss2)]
  exact dispatchResourcesOr_at (r := r3) (rest := rest) hv3

/-- The first verb is absent, the second path misses, and the third path is rendered. -/
theorem dispatchResourcesOr_at_third_verb {S : Type} {P1 P2 P3 : Type}
    {r1 : Resource S P1} {r2 : Resource S P2} {r3 : Resource S P3}
    {rest : Resources S} {fallback : Request → S → S × Response}
    {method : Method} {act2 : Act S P2} {act3 : Act S P3}
    {params : P3} {body : ByteArray} {s : S}
    (hv1 : r1.act method = none)
    (hv2 : r2.act method = some act2)
    (hmiss : matchSegs r2.path (pathSegs r3.path params) = none)
    (hv3 : r3.act method = some act3) :
    dispatchResourcesOr (.cons r1 (.cons r2 (.cons r3 rest))) fallback
        (onPath method r3.path params body) s =
      act3 params (onPath method r3.path params body) s := by
  rw [resourceOr_verb (req := onPath method r3.path params body) hv1]
  rw [resourceOr_path (req := onPath method r3.path params body) hv2
      (onPath_miss r2.path r3.path params method body hmiss)]
  exact dispatchResourcesOr_at (r := r3) (rest := rest) hv3

/-- `P` holds of every handler that this table can run for `req`, including the fallback. -/
inductive RoutesOk {S : Type} (req : Request) (s : S) (P : (S × Response) → Prop) :
    Resources S → Prop where
  | nil : RoutesOk req s P .nil
  | cons {Params : Type} (r : Resource S Params) (rest : Resources S)
      (hrest : RoutesOk req s P rest)
      (hact : ∀ (act : Act S Params) (params : Params),
          r.act req.method = some act →
          matchSegs r.path (splitAbs req.target.path) = some params →
          P (act params req s)) :
      RoutesOk req s P (.cons r rest)

theorem dispatchResourcesOr_ok {S : Type} {req : Request} {s : S}
    {P : (S × Response) → Prop} {routes : Resources S}
    {fallback : Request → S → S × Response}
    (hfb : P (fallback req s)) (hok : RoutesOk req s P routes) :
    P (dispatchResourcesOr routes fallback req s) := by
  induction hok with
  | nil =>
    rw [resourceOr_nil]
    exact hfb
  | cons r rest hrest hact ih =>
    match hverb : r.act req.method with
    | none =>
      rw [resourceOr_verb hverb]
      exact ih
    | some act =>
      match hpath : matchSegs r.path (splitAbs req.target.path) with
      | none =>
        rw [resourceOr_path hverb hpath]
        exact ih
      | some params =>
        rw [resourceOr_hit hverb hpath]
        exact hact act params hverb hpath

/-- The resource `dispatchResourcesOr` runs: the first path that has `method` and matches `segs`.
Earlier resources are skipped because the verb is absent or the path misses. -/
inductive FirstMatch {S : Type} : Resources S → Method → List String → Type 1 where
  | hit {Params : Type} {method : Method} {segs : List String}
      (r : Resource S Params) (rest : Resources S)
      (params : Params) (act : Act S Params)
      (hv : r.act method = some act)
      (hp : matchSegs r.path segs = some params) :
      FirstMatch (.cons r rest) method segs
  | skipVerb {Params : Type} {method : Method} {segs : List String}
      (r : Resource S Params) (rest : Resources S)
      (hv : r.act method = none)
      (h : FirstMatch rest method segs) :
      FirstMatch (.cons r rest) method segs
  | skipPath {Params : Type} {method : Method} {segs : List String}
      (r : Resource S Params) (rest : Resources S)
      (act : Act S Params)
      (hv : r.act method = some act)
      (hp : matchSegs r.path segs = none)
      (h : FirstMatch rest method segs) :
      FirstMatch (.cons r rest) method segs

namespace FirstMatch

/-- The handler named by this match. A closed term reduces; a tactic proof does not. -/
def apply {S : Type} {rs : Resources S} {method : Method} {segs : List String}
    (h : FirstMatch rs method segs) (req : Request) (s : S) : S × Response :=
  match h with
  | .hit _ _ params act _ _ => act params req s
  | .skipVerb _ _ _ hrest => apply hrest req s
  | .skipPath _ _ _ _ _ hrest => apply hrest req s

/-- Skip one resource whose path misses every filling of `q`, then use `h`. -/
def skipMiss {S : Type} {Params σ : Type}
    (r : Resource S Params) (rest : Resources S) (method : Method)
    (q : Path σ) (params : σ) (act : Act S Params)
    (hv : r.act method = some act)
    (hmiss : pathMiss r.path q = true)
    (h : FirstMatch rest method (pathSegs q params)) :
    FirstMatch (.cons r rest) method (pathSegs q params) :=
  .skipPath r rest act hv (matchSegs_pathMiss q r.path params hmiss) h

end FirstMatch

theorem dispatchResourcesOr_firstMatch_of {S : Type} {rs : Resources S}
    {method : Method} {segs : List String}
    (h : FirstMatch rs method segs) :
    ∀ (req : Request) (s : S) (fallback : Request → S → S × Response),
      req.method = method →
      splitAbs req.target.path = segs →
      dispatchResourcesOr rs fallback req s = FirstMatch.apply h req s := by
  induction h with
  | hit r rest params act hv hp =>
    intro req s fallback hm hs
    simp only [FirstMatch.apply]
    rw [← hm] at hv
    rw [← hs] at hp
    exact resourceOr_hit hv hp
  | skipVerb r rest hv h ih =>
    intro req s fallback hm hs
    simp only [FirstMatch.apply]
    rw [← hm] at hv
    rw [resourceOr_verb hv]
    exact ih req s fallback hm hs
  | skipPath r rest act hv hp h ih =>
    intro req s fallback hm hs
    simp only [FirstMatch.apply]
    rw [← hm] at hv
    rw [← hs] at hp
    rw [resourceOr_path hv hp]
    exact ih req s fallback hm hs

/-- `req` runs the handler `h` names. `h` is indexed by this request's method and path segments. -/
theorem dispatchResourcesOr_firstMatch {S : Type} {rs : Resources S}
    {req : Request} {s : S} {fallback : Request → S → S × Response}
    (h : FirstMatch rs req.method (splitAbs req.target.path)) :
    dispatchResourcesOr rs fallback req s = FirstMatch.apply h req s :=
  dispatchResourcesOr_firstMatch_of h req s fallback rfl rfl

/-- Rendering `path` at `params` runs the handler `h` names for those segments. -/
theorem dispatchResourcesOr_rendered {S : Type} {Params : Type} {rs : Resources S}
    {fallback : Request → S → S × Response} {method : Method}
    {path : Path Params} {params : Params} {body : ByteArray} {s : S}
    (h : FirstMatch rs method (pathSegs path params)) :
    dispatchResourcesOr rs fallback (onPath method path params body) s =
      FirstMatch.apply h (onPath method path params body) s :=
  dispatchResourcesOr_firstMatch_of h (onPath method path params body) s fallback rfl
    (by simp [onPath, split_renderPath])

private def counted : Endpoint Nat Unit where
  method := .get
  path := about.path
  handle := fun _ _ n => (n + 1, Response.ok ByteArray.empty)

#guard dispatch (.cons counted .nil) (onPath .get about.path () ByteArray.empty) 0 ==
  some (1, Response.ok ByteArray.empty)

private structure RowState where
  primary : List String
  secondary : List Nat

private def nums : Resource RowState Unit where
  path := about.path
  get := some fun _ _ s =>
    ({ s with primary := "n" :: s.primary }, Response.ok ByteArray.empty)
  post := some fun _ req s =>
    ({ s with secondary := req.body.size :: s.secondary },
      Response.ok ByteArray.empty)

private def keepState (_req : Request) (s : RowState) : RowState × Response :=
  (s, Response.ok ByteArray.empty)

#guard (dispatchResourcesOr (.cons nums .nil) keepState
    (onPath .head about.path () ByteArray.empty)
    { primary := ["a"], secondary := [1] }).1.primary == ["n", "a"]
#guard (dispatchResourcesOr (.cons nums .nil) keepState
    (onPath .post about.path () "zz".toByteArray)
    { primary := ["a"], secondary := [1] }).1.secondary == [2, 1]
#guard (dispatchResourcesOr (.cons nums .nil) keepState
    (onPath .put about.path () ByteArray.empty)
    { primary := ["a"], secondary := [1] }).1.primary == ["a"]

end Web
