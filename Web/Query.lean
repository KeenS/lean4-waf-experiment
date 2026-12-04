/-
Query parameters on an origin-form target.
The target already stores the raw query. `queryOf` splits that string on `&` and `=`,
percent-decodes each piece, and reads it with a schema. A handler takes the schema's
values and does not scan the query string.
`+` decodes as a space. Absent query and `?` with an empty query are both no pairs.
-/

import Std.Data.String.ToNat
import Web.Http.Message

namespace Web

open Http

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a'.toNat ≤ c.toNat && c.toNat ≤ 'f'.toNat then some (c.toNat - 'a'.toNat + 10)
  else if 'A'.toNat ≤ c.toNat && c.toNat ≤ 'F'.toNat then some (c.toNat - 'A'.toNat + 10)
  else none

/-- One query character. Unreserved characters stay as themselves. Other ASCII bytes use `%HH`. -/
def encodeAtom (c : Char) : List Char :=
  if isUnreserved c then
    [c]
  else
    ['%', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]

def encodeChars (cs : List Char) : List Char :=
  cs.flatMap encodeAtom

/-- Percent-decode. `+` is a space. A dangling `%` fails. -/
def decodeChars : List Char → Option (List Char)
  | [] => some []
  | c :: cs =>
    if c == '+' then
      (decodeChars cs).map (' ' :: ·)
    else if c == '%' then
      match cs with
      | h1 :: h2 :: rest =>
        match hexVal h1, hexVal h2 with
        | some a, some b =>
          if 16 * a + b < 128 then
            (decodeChars rest).map (Char.ofNat (16 * a + b) :: ·)
          else
            none
        | _, _ => none
      | _ => none
    else if c.toNat < 128 then
      (decodeChars cs).map (c :: ·)
    else
      none

private theorem hexVal_digitChar (k : Nat) (hk : k < 16) : hexVal (Nat.digitChar k) = some k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => native_decide
  | _ + 16 => omega

private theorem hexDigit_digitChar (k : Nat) (hk : k < 16) : isHexDigit (Nat.digitChar k) = true := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => native_decide
  | _ + 16 => omega

private theorem plus_unreserved : isUnreserved '+' = false := by native_decide
private theorem pct_unreserved : isUnreserved '%' = false := by native_decide
private theorem slash_unreserved : isUnreserved '/' = false := by native_decide
private theorem q_unreserved : isUnreserved '?' = false := by native_decide
private theorem amp_unreserved : isUnreserved '&' = false := by native_decide
private theorem eq_unreserved : isUnreserved '=' = false := by native_decide
private theorem pct_ne_plus : ('%' == '+') = false := by native_decide
private theorem pct_or : ('%' == '/' || '%' == '?') = false := by native_decide
private theorem pct_pct : ('%' == '%') = true := by native_decide
private theorem amp_or : ('&' == '/' || '&' == '?') = false := by native_decide
private theorem amp_pct : ('&' == '%') = false := by native_decide
private theorem amp_pchar : isPCharAtom '&' = true := by native_decide
private theorem eq_or : ('=' == '/' || '=' == '?') = false := by native_decide
private theorem eq_pct : ('=' == '%') = false := by native_decide
private theorem eq_pchar : isPCharAtom '=' = true := by native_decide

private theorem unreserved_ne (c d : Char) (hd : isUnreserved d = false)
    (h : isUnreserved c = true) : (c == d) = false := by
  cases hb : c == d with
  | false => rfl
  | true =>
    rw [beq_iff_eq.mp hb] at h
    simp [hd] at h

private theorem char_le_of_val (c : Char) {n : Nat} (hn : n ≤ 127) (h : c.val.toNat ≤ n) :
    c.toNat ≤ 127 := by
  simp only [Char.toNat] at *
  omega

private theorem isUpper_ascii (c : Char) (h : c.isUpper = true) : c.toNat ≤ 127 := by
  simp only [Char.isUpper, decide_eq_true_eq] at h
  exact char_le_of_val c (n := 'Z'.val.toNat) (by decide) ((UInt32.le_iff_toNat_le).mp h.2)

private theorem isLower_ascii (c : Char) (h : c.isLower = true) : c.toNat ≤ 127 := by
  simp only [Char.isLower, Bool.and_eq_true, decide_eq_true_eq] at h
  exact char_le_of_val c (n := 'z'.val.toNat) (by decide) ((UInt32.le_iff_toNat_le).mp h.2)

private theorem isAlpha_ascii (c : Char) (h : c.isAlpha = true) : c.toNat ≤ 127 := by
  simp only [Char.isAlpha, Bool.or_eq_true] at h
  cases h with
  | inl h => exact isUpper_ascii c h
  | inr h => exact isLower_ascii c h

private theorem isDigit_ascii (c : Char) (h : c.isDigit = true) : c.toNat ≤ 127 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact char_le_of_val c (n := '9'.val.toNat) (by decide) ((UInt32.le_iff_toNat_le).mp h.2)

private theorem lit_ascii (c d : Char) (h : c = d) (hd : d.toNat ≤ 127) : c.toNat ≤ 127 := by
  simpa [h] using hd

private theorem unreserved_le (c : Char) (h : isUnreserved c = true) : c.toNat ≤ 127 := by
  simp only [isUnreserved] at h
  cases ha : c.isAlpha with
  | true => exact isAlpha_ascii c ha
  | false =>
    simp only [ha, Bool.false_or] at h
    cases hd : c.isDigit with
    | true => exact isDigit_ascii c hd
    | false =>
      simp only [hd, Bool.false_or] at h
      cases hm : decide (c = '-') with
      | true => exact lit_ascii c '-' (decide_eq_true_eq.mp hm) (by decide)
      | false =>
        simp only [hm, Bool.false_or] at h
        cases hm : decide (c = '.') with
        | true => exact lit_ascii c '.' (decide_eq_true_eq.mp hm) (by decide)
        | false =>
          simp only [hm, Bool.false_or] at h
          cases hm : decide (c = '_') with
          | true => exact lit_ascii c '_' (decide_eq_true_eq.mp hm) (by decide)
          | false =>
            simp only [hm, Bool.false_or] at h
            exact lit_ascii c '~' (decide_eq_true_eq.mp h) (by decide)

theorem unreserved_ascii (c : Char) (h : isUnreserved c = true) : c.toNat < 128 := by
  have hle := unreserved_le c h
  omega

theorem decode_unreserved (c : Char) (rest : List Char)
    (hu : isUnreserved c = true) (ha : c.toNat < 128) :
    decodeChars (c :: rest) = (decodeChars rest).map (c :: ·) := by
  have hp := unreserved_ne c '+' plus_unreserved hu
  have hm := unreserved_ne c '%' pct_unreserved hu
  conv => lhs; unfold decodeChars
  simp [hp, hm, ha]

theorem decode_encode_pct (c : Char) (rest : List Char)
    (ha : c.toNat < 128) (hu : isUnreserved c = false) :
    decodeChars (encodeAtom c ++ rest) = (decodeChars rest).map (c :: ·) := by
  have hdiv : c.toNat / 16 < 16 := by omega
  have hmod : c.toNat % 16 < 16 := by omega
  have hv1 := hexVal_digitChar _ hdiv
  have hv2 := hexVal_digitChar _ hmod
  have hsum : 16 * (c.toNat / 16) + c.toNat % 16 = c.toNat := Nat.div_add_mod c.toNat 16
  conv => lhs; unfold encodeAtom; simp only [hu]
  conv => lhs; unfold decodeChars
  simp [pct_ne_plus, hv1, hv2, hsum, ha, Char.ofNat_toNat]

theorem decode_encodeAtom (c : Char) (rest : List Char) (ha : c.toNat < 128) :
    decodeChars (encodeAtom c ++ rest) = (decodeChars rest).map (c :: ·) := by
  cases hu : isUnreserved c with
  | true =>
    unfold encodeAtom
    rw [ite_eq_left (by simpa using hu)]
    exact decode_unreserved c rest hu ha
  | false =>
    exact decode_encode_pct c rest ha hu

theorem decode_encodeChars (cs rest : List Char) (h : ∀ c ∈ cs, c.toNat < 128) :
    decodeChars (encodeChars cs ++ rest) = (decodeChars rest).map (cs ++ ·) := by
  induction cs generalizing rest with
  | nil =>
    simp only [encodeChars, List.flatMap_nil, List.nil_append]
    cases hdec : decodeChars rest with
    | none => rfl
    | some xs => simp
  | cons c cs ih =>
    have hc : c.toNat < 128 := h c (by simp)
    have htail : ∀ d ∈ cs, d.toNat < 128 := fun d hd => h d (by simp [hd])
    have hflat : encodeChars (c :: cs) = encodeAtom c ++ encodeChars cs := by
      simp [encodeChars, List.flatMap_cons]
    rw [hflat, List.append_assoc, decode_encodeAtom c (encodeChars cs ++ rest) hc,
      ih rest htail]
    cases hdec : decodeChars rest with
    | none => rfl
    | some xs => rfl

theorem decode_encode (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 128) :
    decodeChars (encodeChars cs) = some cs := by
  have hround := decode_encodeChars cs [] h
  simp only [List.append_nil] at hround
  have hempty : decodeChars ([] : List Char) = some [] := by
    unfold decodeChars
    rfl
  rw [hempty] at hround
  simpa using hround

private theorem queryOk_unreserved (c : Char) (rest : List Char) (hu : isUnreserved c = true) :
    queryOkList (c :: rest) = queryOkList rest := by
  have hs := unreserved_ne c '/' slash_unreserved hu
  have hq := unreserved_ne c '?' q_unreserved hu
  have hp := unreserved_ne c '%' pct_unreserved hu
  have hor : (c == '/' || c == '?') = false := by simp [hs, hq]
  conv => lhs; unfold queryOkList
  rw [hor, hp]
  simp [isPCharAtom, hu]

private theorem queryOk_pct (h1 h2 : Char) (rest : List Char)
    (hh1 : isHexDigit h1 = true) (hh2 : isHexDigit h2 = true) :
    queryOkList ('%' :: h1 :: h2 :: rest) = queryOkList rest := by
  conv => lhs; unfold queryOkList
  rw [pct_or, pct_pct]
  simp [hh1, hh2]

theorem queryOk_encodeAtom (c : Char) (rest : List Char) (ha : c.toNat < 128) :
    queryOkList (encodeAtom c ++ rest) = queryOkList rest := by
  cases hu : isUnreserved c with
  | true =>
    unfold encodeAtom
    rw [ite_eq_left (by simpa using hu)]
    exact queryOk_unreserved c rest hu
  | false =>
    have hdiv : c.toNat / 16 < 16 := by omega
    have hmod : c.toNat % 16 < 16 := by omega
    unfold encodeAtom
    rw [ite_eq_right (by simp [hu])]
    have hlist :
        ['%', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)] ++ rest =
          '%' :: Nat.digitChar (c.toNat / 16) :: Nat.digitChar (c.toNat % 16) :: rest := by
      rfl
    rw [hlist]
    exact queryOk_pct _ _ rest (hexDigit_digitChar _ hdiv) (hexDigit_digitChar _ hmod)

theorem queryOk_encodeChars (cs rest : List Char) (h : ∀ c ∈ cs, c.toNat < 128) :
    queryOkList (encodeChars cs ++ rest) = queryOkList rest := by
  induction cs generalizing rest with
  | nil => simp [encodeChars]
  | cons c cs ih =>
    have hc : c.toNat < 128 := h c (by simp)
    have htail : ∀ d ∈ cs, d.toNat < 128 := fun d hd => h d (by simp [hd])
    have hflat : encodeChars (c :: cs) = encodeAtom c ++ encodeChars cs := by
      simp [encodeChars, List.flatMap_cons]
    rw [hflat, List.append_assoc, queryOk_encodeAtom c (encodeChars cs ++ rest) hc]
    exact ih rest htail

private theorem queryOk_amp (rest : List Char) : queryOkList ('&' :: rest) = queryOkList rest := by
  conv => lhs; unfold queryOkList
  rw [amp_or, amp_pct]
  simp [amp_pchar]

private theorem queryOk_eq (rest : List Char) : queryOkList ('=' :: rest) = queryOkList rest := by
  conv => lhs; unfold queryOkList
  rw [eq_or, eq_pct]
  simp [eq_pchar]

/-- A parameter name: non-empty and unreserved, so it is not percent-encoded. -/
def qNameOk (s : String) : Bool :=
  !s.isEmpty && s.toList.all isUnreserved

structure QName where
  value : String
  ok : qNameOk value = true

private theorem qName_parts (n : QName) :
    n.value.toList ≠ [] ∧ ∀ c ∈ n.value.toList, isUnreserved c = true := by
  have h := n.ok
  rw [qNameOk, Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro hempty
    have he : n.value = "" := by
      have hback := (String.ofList_toList (s := n.value)).symm
      simp [hempty] at hback
      exact hback
    have hemptyName : n.value.isEmpty = true := by simp [he]
    simp [hemptyName] at h
  · exact h.2

theorem qName_ascii (n : QName) : ∀ c ∈ n.value.toList, c.toNat < 128 :=
  fun c hc => unreserved_ascii c ((qName_parts n).2 c hc)

/-- Fields in order. The product ends in `Unit`. A string slot is the decoded text. -/
inductive QSchema : Type → Type 1 where
  | nil : QSchema Unit
  | str : QName → QSchema ρ → QSchema (String × ρ)
  | nat : QName → QSchema ρ → QSchema (Nat × ρ)

/-- Every string slot is ASCII, so percent-encoding round-trips. -/
def qAscii {ρ : Type} : QSchema ρ → ρ → Prop
  | .nil, _ => True
  | .str _ rest, (s, tail) => (∀ c ∈ s.toList, c.toNat < 128) ∧ qAscii rest tail
  | .nat _ rest, (_, tail) => qAscii rest tail

def qpairs {ρ : Type} : QSchema ρ → ρ → List (String × String)
  | .nil, () => []
  | .str name rest, (s, tail) => (name.value, s) :: qpairs rest tail
  | .nat name rest, (n, tail) => (name.value, Nat.repr n) :: qpairs rest tail

def readQuery {ρ : Type} : QSchema ρ → List (String × String) → Option ρ
  | .nil, [] => some ()
  | .nil, _ :: _ => none
  | .str _ _, [] => none
  | .str name rest, (n, v) :: ps =>
    if n == name.value then
      (readQuery rest ps).map (v, ·)
    else
      none
  | .nat _ _, [] => none
  | .nat name rest, (n, v) :: ps =>
    if n == name.value then
      match v.toNat? with
      | some k => (readQuery rest ps).map (k, ·)
      | none => none
    else
      none

private theorem repr_ascii (n : Nat) : ∀ c ∈ (Nat.repr n).toList, c.toNat < 128 := by
  rw [Nat.toList_repr]
  intro c hc
  exact unreserved_ascii c (by
    have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    simp [isUnreserved, hd])

theorem read_qpairs {ρ : Type} (s : QSchema ρ) (v : ρ) (h : qAscii s v) :
    readQuery s (qpairs s v) = some v := by
  induction s with
  | nil =>
    cases v
    simp [qpairs, readQuery]
  | str name rest ih =>
    cases v with
    | mk s tail =>
      have hn : (name.value == name.value) = true := beq_self_eq_true name.value
      simp only [qpairs, readQuery]
      rw [hn]
      simp [ih tail h.2]
  | nat name rest ih =>
    cases v with
    | mk n tail =>
      have hn : (name.value == name.value) = true := beq_self_eq_true name.value
      simp only [qpairs, readQuery, Nat.toNat?_repr]
      rw [hn]
      simp [ih tail h]

def avoids (stop : Char) (cs : List Char) : Prop :=
  ∀ c ∈ cs, (c == stop) = false

private theorem digitChar_avoids (k : Nat) (hk : k < 16) (stop : Char)
    (hs : stop = '&' ∨ stop = '=') : (Nat.digitChar k == stop) = false := by
  cases hs with
  | inl h =>
    subst h
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => native_decide
    | _ + 16 => omega
  | inr h =>
    subst h
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => native_decide
    | _ + 16 => omega

private theorem pct_avoids (stop : Char) (hs : stop = '&' ∨ stop = '=') : ('%' == stop) = false := by
  cases hs with
  | inl h => subst h; native_decide
  | inr h => subst h; native_decide

private theorem encodeAtom_avoids (c : Char) (ha : c.toNat < 128) (stop : Char)
    (hs : stop = '&' ∨ stop = '=') : avoids stop (encodeAtom c) := by
  cases hu : isUnreserved c with
  | true =>
    intro d hd
    have hatom : encodeAtom c = [c] := by
      unfold encodeAtom
      rw [ite_eq_left (by simpa using hu)]
    simp [hatom] at hd
    subst hd
    cases hs with
    | inl hstop =>
      subst hstop
      exact unreserved_ne d '&' amp_unreserved hu
    | inr hstop =>
      subst hstop
      exact unreserved_ne d '=' eq_unreserved hu
  | false =>
    intro d hd
    have hatom : encodeAtom c =
        ['%', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)] := by
      unfold encodeAtom
      rw [ite_eq_right (by simp [hu])]
    simp [hatom, List.mem_cons] at hd
    have hdiv : c.toNat / 16 < 16 := by omega
    have hmod : c.toNat % 16 < 16 := by omega
    rcases hd with rfl | rfl | rfl
    · exact pct_avoids stop hs
    · exact digitChar_avoids _ hdiv stop hs
    · exact digitChar_avoids _ hmod stop hs

theorem encodeChars_avoids (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 128) (stop : Char)
    (hs : stop = '&' ∨ stop = '=') : avoids stop (encodeChars cs) := by
  induction cs with
  | nil => intro d hd; simp [encodeChars] at hd
  | cons c cs ih =>
    intro d hd
    have hflat : encodeChars (c :: cs) = encodeAtom c ++ encodeChars cs := by
      simp [encodeChars, List.flatMap_cons]
    rw [hflat, List.mem_append] at hd
    rcases hd with hd | hd
    · exact encodeAtom_avoids c (h c (by simp)) stop hs d hd
    · exact ih (fun e he => h e (by simp [he])) d hd

private theorem encodeChars_nonempty (cs : List Char) (hne : cs ≠ []) (h : ∀ c ∈ cs, c.toNat < 128) :
    encodeChars cs ≠ [] := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs =>
    intro hempty
    have hflat : encodeChars (c :: cs) = encodeAtom c ++ encodeChars cs := by
      simp [encodeChars, List.flatMap_cons]
    rw [hflat, List.append_eq_nil_iff] at hempty
    have ha : c.toNat < 128 := h c (by simp)
    cases hu : isUnreserved c with
    | true =>
      have hatom : encodeAtom c = [c] := by
        unfold encodeAtom
        rw [ite_eq_left (by simpa using hu)]
      simp [hatom] at hempty
    | false =>
      have hatom : encodeAtom c =
          ['%', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)] := by
        unfold encodeAtom
        rw [ite_eq_right (by simp [hu])]
      simp [hatom] at hempty

/-- Split on the first `stop`. The separator is dropped. -/
def splitOn (stop : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == stop then
      some ([], cs)
    else
      (splitOn stop cs).map fun (pre, suf) => (c :: pre, suf)

private theorem splitOn_append (stop : Char) (pre suf : List Char)
    (h : avoids stop pre) :
    splitOn stop (pre ++ stop :: suf) = some (pre, suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    conv => lhs; unfold splitOn
    rw [beq_self_eq_true stop]
    rfl
  | cons c pre ih =>
    simp only [List.cons_append]
    conv => lhs; unfold splitOn
    have hc : (c == stop) = false := h c (by simp)
    simp [hc, ih (fun d hd => h d (by simp [hd]))]

private theorem splitOn_none (stop : Char) (cs : List Char) (h : avoids stop cs) :
    splitOn stop cs = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    conv => lhs; unfold splitOn
    have hc : (c == stop) = false := h c (by simp)
    simp [hc, ih (fun d hd => h d (by simp [hd]))]

def renderTail : List (List Char × List Char) → List Char
  | [] => []
  | (n, v) :: ps => '&' :: n ++ '=' :: v ++ renderTail ps

def renderRaw : List (List Char × List Char) → List Char
  | [] => []
  | (n, v) :: ps => n ++ '=' :: v ++ renderTail ps

private theorem renderTail_render (ps : List (List Char × List Char)) :
    renderTail ps = match ps with
      | [] => []
      | _ => '&' :: renderRaw ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    cases p
    simp [renderTail, renderRaw]

/-- Parse `name=value` pairs separated by `&`. Fuel bounds the number of pairs. -/
def parseAll (fuel : Nat) (cs : List Char) : Option (List (List Char × List Char)) :=
  match cs with
  | [] => some []
  | c :: cs =>
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match splitOn '=' (c :: cs) with
      | none => none
      | some (name, afterEq) =>
        if name.isEmpty then
          none
        else
          match splitOn '&' afterEq with
          | none => some [(name, afterEq)]
          | some (value, rest) =>
            if rest.isEmpty then
              none
            else
              (parseAll fuel rest).map fun ps => (name, value) :: ps

private def rawOk (p : List Char × List Char) : Prop :=
  avoids '=' p.1 ∧ avoids '&' p.1 ∧ avoids '=' p.2 ∧ avoids '&' p.2 ∧ p.1 ≠ []

private theorem parseAll_render (fuel : Nat) (ps : List (List Char × List Char))
    (hok : ∀ p ∈ ps, rawOk p) (hf : (renderRaw ps).length ≤ fuel) :
    parseAll fuel (renderRaw ps) = some ps := by
  induction ps generalizing fuel with
  | nil =>
    conv => lhs; unfold parseAll
    simp [renderRaw]
  | cons p ps ih =>
    rcases p with ⟨n, v⟩
    have hp := hok (n, v) (by simp)
    have htail : ∀ q ∈ ps, rawOk q := fun q hq => hok q (by simp [hq])
    have hname : avoids '=' n := hp.1
    have hamp : avoids '&' v := hp.2.2.2.1
    have hne : n ≠ [] := hp.2.2.2.2
    cases n with
    | nil => exact absurd rfl hne
    | cons c cs =>
      cases ps with
      | nil =>
        have hrender : renderRaw [((c :: cs), v)] = c :: (cs ++ '=' :: v) := by
          simp [renderRaw, renderTail, List.cons_append]
        have hlen : 0 < fuel := by
          rw [hrender] at hf
          simp [List.length_cons] at hf
          omega
        cases fuel with
        | zero => omega
        | succ fuel =>
          rw [hrender]
          conv => lhs; unfold parseAll
          dsimp
          have hs := splitOn_append '=' (c :: cs) v hname
          have hnone := splitOn_none '&' v hamp
          have hs' : splitOn '=' (c :: (cs ++ '=' :: v)) = some (c :: cs, v) := by
            simpa [List.cons_append] using hs
          rw [hs']
          dsimp
          rw [hnone]
      | cons q qs =>
        have hrender : renderRaw (((c :: cs), v) :: q :: qs) =
            c :: (cs ++ '=' :: v ++ '&' :: renderRaw (q :: qs)) := by
          simp [renderRaw, renderTail, List.cons_append]
        cases fuel with
        | zero =>
          rw [hrender] at hf
          simp [List.length_cons] at hf
        | succ fuel =>
          have hrest : parseAll fuel (renderRaw (q :: qs)) = some (q :: qs) :=
            ih fuel htail (by
              rw [hrender] at hf
              simp [List.length_cons, List.length_append] at hf
              omega)
          rw [hrender]
          conv => lhs; unfold parseAll
          dsimp
          have hs := splitOn_append '=' (c :: cs) (v ++ '&' :: renderRaw (q :: qs)) hname
          have hampSplit := splitOn_append '&' v (renderRaw (q :: qs)) hamp
          have hs' : splitOn '=' (c :: (cs ++ '=' :: v ++ '&' :: renderRaw (q :: qs))) =
              some (c :: cs, v ++ '&' :: renderRaw (q :: qs)) := by
            simpa [List.cons_append] using hs
          have hemptyR : (renderRaw (q :: qs)).isEmpty = false := by
            cases q with
            | mk n2 v2 =>
              have hq := htail (n2, v2) (by simp)
              cases n2 with
              | nil => exact absurd rfl hq.2.2.2.2
              | cons d ds =>
                have hr : renderRaw ((d :: ds, v2) :: qs) =
                    d :: (ds ++ '=' :: v2 ++ renderTail qs) := by
                  simp [renderRaw, List.cons_append]
                rw [hr]
                rfl
          rw [hs']
          dsimp
          rw [hampSplit]
          dsimp
          simp [hemptyR, hrest]

def encodedPairs (ps : List (String × String)) : List (List Char × List Char) :=
  ps.map fun (n, v) => (encodeChars n.toList, encodeChars v.toList)

private theorem encoded_rawOk (ps : List (String × String))
    (h : ∀ p ∈ ps, (∀ c ∈ p.1.toList, c.toNat < 128) ∧ p.1.toList ≠ [] ∧
      (∀ c ∈ p.2.toList, c.toNat < 128)) :
    ∀ p ∈ encodedPairs ps, rawOk p := by
  intro p hp
  simp [encodedPairs] at hp
  rcases hp with ⟨n, v, hmem, rfl⟩
  have hv := h (n, v) hmem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact encodeChars_avoids n.toList hv.1 '=' (by simp)
  · exact encodeChars_avoids n.toList hv.1 '&' (by simp)
  · exact encodeChars_avoids v.toList hv.2.2 '=' (by simp)
  · exact encodeChars_avoids v.toList hv.2.2 '&' (by simp)
  · exact encodeChars_nonempty n.toList hv.2.1 hv.1

def decodeComp (cs : List Char) : Option String :=
  (decodeChars cs).map String.ofList

def decodeAll : List (List Char × List Char) → Option (List (String × String))
  | [] => some []
  | (n, v) :: ps =>
    match decodeComp n, decodeComp v, decodeAll ps with
    | some ns, some vs, some rest => some ((ns, vs) :: rest)
    | _, _, _ => none

private theorem decodeAll_encoded (ps : List (String × String))
    (h : ∀ p ∈ ps, (∀ c ∈ p.1.toList, c.toNat < 128) ∧ (∀ c ∈ p.2.toList, c.toNat < 128)) :
    decodeAll (encodedPairs ps) = some ps := by
  induction ps with
  | nil => simp [encodedPairs, decodeAll]
  | cons p ps ih =>
    rcases p with ⟨n, v⟩
    have hp := h (n, v) (by simp)
    have htail : ∀ q ∈ ps, (∀ c ∈ q.1.toList, c.toNat < 128) ∧ (∀ c ∈ q.2.toList, c.toNat < 128) :=
      fun q hq => h q (by simp [hq])
    have hn := decode_encode n.toList hp.1
    have hv := decode_encode v.toList hp.2
    have hih := ih htail
    simp only [encodedPairs, List.map_cons] at hih ⊢
    conv => lhs; unfold decodeAll
    simp [decodeComp, hn, hv, String.ofList_toList, hih]

/-- `name=value` pairs, percent-encoded, joined by `&`. -/
def renderPairs (ps : List (String × String)) : List Char :=
  renderRaw (encodedPairs ps)

def renderQuery {ρ : Type} (s : QSchema ρ) (v : ρ) : String :=
  String.ofList (renderPairs (qpairs s v))

private theorem qpairs_bounds {ρ : Type} (s : QSchema ρ) (v : ρ) (h : qAscii s v) :
    ∀ p ∈ qpairs s v, (∀ c ∈ p.1.toList, c.toNat < 128) ∧ p.1.toList ≠ [] ∧
      (∀ c ∈ p.2.toList, c.toNat < 128) := by
  induction s with
  | nil =>
    cases v
    simp [qpairs]
  | str name rest ih =>
    cases v with
    | mk s tail =>
      intro p hp
      simp [qpairs] at hp
      rcases hp with rfl | hp
      · exact ⟨qName_ascii name, (qName_parts name).1, h.1⟩
      · exact ih tail h.2 p hp
  | nat name rest ih =>
    cases v with
    | mk n tail =>
      intro p hp
      simp [qpairs] at hp
      rcases hp with rfl | hp
      · exact ⟨qName_ascii name, (qName_parts name).1, repr_ascii n⟩
      · exact ih tail h p hp

private theorem render_len (ps : List (String × String))
    (h : ∀ p ∈ ps, (∀ c ∈ p.1.toList, c.toNat < 128) ∧ p.1.toList ≠ [] ∧
      (∀ c ∈ p.2.toList, c.toNat < 128)) :
    parseAll (renderPairs ps).length (renderPairs ps) = some (encodedPairs ps) := by
  exact parseAll_render (renderPairs ps).length (encodedPairs ps) (encoded_rawOk ps h) (Nat.le_refl _)

/-- Parse a raw query. Empty input is no pairs. -/
def parseQuery (cs : List Char) : Option (List (String × String)) :=
  (parseAll cs.length cs).bind decodeAll

theorem parse_renderPairs (ps : List (String × String))
    (h : ∀ p ∈ ps, (∀ c ∈ p.1.toList, c.toNat < 128) ∧ p.1.toList ≠ [] ∧
      (∀ c ∈ p.2.toList, c.toNat < 128)) :
    parseQuery (renderPairs ps) = some ps := by
  have hparse := render_len ps h
  have hdec := decodeAll_encoded ps (fun p hp => ⟨(h p hp).1, (h p hp).2.2⟩)
  unfold parseQuery
  simp only [renderPairs] at hparse ⊢
  rw [hparse]
  simp [hdec]

theorem query_round {ρ : Type} (s : QSchema ρ) (v : ρ) (h : qAscii s v) :
    (parseQuery (renderQuery s v).toList).bind (readQuery s) = some v := by
  have hlist : (renderQuery s v).toList = renderPairs (qpairs s v) := by
    simp [renderQuery, String.toList_ofList]
  rw [hlist]
  simp [parse_renderPairs (qpairs s v) (qpairs_bounds s v h), read_qpairs s v h]

private theorem queryOk_renderPairs (ps : List (String × String)) (rest : List Char)
    (h : ∀ p ∈ ps, (∀ c ∈ p.1.toList, c.toNat < 128) ∧ (∀ c ∈ p.2.toList, c.toNat < 128)) :
    queryOkList (renderPairs ps ++ rest) = queryOkList rest := by
  induction ps generalizing rest with
  | nil => simp [renderPairs, encodedPairs, renderRaw]
  | cons p ps ih =>
    rcases p with ⟨n, v⟩
    have hp := h (n, v) (by simp)
    have htail : ∀ q ∈ ps, (∀ c ∈ q.1.toList, c.toNat < 128) ∧ (∀ c ∈ q.2.toList, c.toNat < 128) :=
      fun q hq => h q (by simp [hq])
    cases ps with
    | nil =>
      have hhead : renderPairs [(n, v)] ++ rest =
          encodeChars n.toList ++ ('=' :: (encodeChars v.toList ++ rest)) := by
        simp [renderPairs, encodedPairs, renderRaw, renderTail, List.append_assoc, List.cons_append]
      rw [hhead, queryOk_encodeChars n.toList _ hp.1, queryOk_eq, queryOk_encodeChars v.toList _ hp.2]
    | cons q qs =>
      have hhead : renderPairs ((n, v) :: q :: qs) ++ rest =
          encodeChars n.toList ++
            ('=' :: (encodeChars v.toList ++ ('&' :: (renderPairs (q :: qs) ++ rest)))) := by
        simp [renderPairs, encodedPairs, renderRaw, renderTail, List.append_assoc, List.cons_append]
      rw [hhead, queryOk_encodeChars n.toList _ hp.1, queryOk_eq, queryOk_encodeChars v.toList _ hp.2,
        queryOk_amp]
      exact ih rest htail

theorem renderQuery_ok {ρ : Type} (s : QSchema ρ) (v : ρ) (h : qAscii s v) :
    queryOk (renderQuery s v) = true := by
  have hlist : (renderQuery s v).toList = renderPairs (qpairs s v) := by
    simp [renderQuery, String.toList_ofList]
  rw [queryOk, hlist]
  have hbounds : ∀ p ∈ qpairs s v,
      (∀ c ∈ p.1.toList, c.toNat < 128) ∧ (∀ c ∈ p.2.toList, c.toNat < 128) :=
    fun p hp =>
      let hb := qpairs_bounds s v h p hp
      ⟨hb.1, hb.2.2⟩
  have hok := queryOk_renderPairs (qpairs s v) [] hbounds
  simpa [queryOkList] using hok

def queryPairs (q : Option String) : Option (List (String × String)) :=
  match q with
  | none => some []
  | some s => parseQuery s.toList

/-- Values of `s` in `t.query`, or `none` when the query does not match `s`. -/
def queryOf {ρ : Type} (t : Target) (s : QSchema ρ) : Option ρ :=
  (queryPairs t.query).bind (readQuery s)

namespace Http.Request

def readQuery {ρ : Type} (req : Request) (s : QSchema ρ) : Option ρ :=
  queryOf req.target s

end Http.Request

private def qN (s : String) (h : qNameOk s = true := by native_decide) : QName :=
  ⟨s, h⟩

private def searchSchema : QSchema (String × Nat × Unit) :=
  .str (qN "q") (.nat (qN "n") .nil)

#guard
  match Target.ofOrigin? "/s?q=buy%20milk&n=2" with
  | some t => queryOf t searchSchema == some ("buy milk", 2, ())
  | none => false

#guard
  match Target.ofOrigin? "/s?n=nope" with
  | some t => queryOf t (.nat (qN "n") .nil) == none
  | none => false

#guard queryOf Target.root .nil == some ()

#guard
  match Target.ofOrigin? "/s?" with
  | some t => queryOf t .nil == some ()
  | none => false

#guard parseQuery "q=buy+milk".toList == some [("q", "buy milk")]

#guard
  let v := ("buy milk", (2, ()))
  let q := renderQuery searchSchema v
  match Target.of? "/s" (some q) with
  | some t => queryOf t searchSchema == some v
  | none => false

#guard
  let req := Request.get (Target.ofOrigin? "/s?q=buy%20milk&n=2" |>.getD Target.root)
  req.readQuery searchSchema == some ("buy milk", 2, ())

end Web
