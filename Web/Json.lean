/-
A JSON value, a reader for a request body, and `jsonResponse`.
`Request.readJson` succeeds when `Content-Type` is `application/json`
and the body is one JSON value. A handler takes the `Json` value and does not
scan the body text. Numbers are integers. Objects keep key order, and `get`
returns the first matching key.
`onJson` builds that request for a rendered path.
`jsonResponse` sends `Json.render` with `Content-Type: application/json`.
-/

import Web.Handler
import Web.Router

namespace Web

open Http

inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (fs : List (String × Json))
deriving Inhabited, BEq

namespace Json

def get (j : Json) (key : String) : Option Json :=
  match j with
  | .obj fs => lookup fs
  | _ => none
where
  lookup : List (String × Json) → Option Json
  | [] => none
  | (k, v) :: rest => if k == key then some v else lookup rest

def asString : Json → Option String
  | .str s => some s
  | _ => none

def asNat : Json → Option Nat
  | .num (.ofNat n) => some n
  | _ => none

def asBool : Json → Option Bool
  | .bool b => some b
  | _ => none

private def jsonHex (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a'.toNat ≤ c.toNat && c.toNat ≤ 'f'.toNat then some (c.toNat - 'a'.toNat + 10)
  else if 'A'.toNat ≤ c.toNat && c.toNat ≤ 'F'.toNat then some (c.toNat - 'A'.toNat + 10)
  else none

private theorem jsonHex_digitChar (k : Nat) (hk : k < 16) : jsonHex (Nat.digitChar k) = some k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => native_decide
  | _ + 16 => omega

def renderStrChar (c : Char) : List Char :=
  if c == '"' then ['\\', '"']
  else if c == '\\' then ['\\', '\\']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c.toNat < 0x20 then
    ['\\', 'u', '0', '0', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]
  else
    [c]

def renderStr (s : String) : List Char :=
  '"' :: (s.toList.flatMap renderStrChar ++ ['"'])

def parseStrChars : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == '"' then
      some ([], cs)
    else if c == '\\' then
      match cs with
      | [] => none
      | e :: rest =>
        if e == '"' then
          (parseStrChars rest).map fun (xs, r) => ('"' :: xs, r)
        else if e == '\\' then
          (parseStrChars rest).map fun (xs, r) => ('\\' :: xs, r)
        else if e == 'n' then
          (parseStrChars rest).map fun (xs, r) => ('\n' :: xs, r)
        else if e == 'r' then
          (parseStrChars rest).map fun (xs, r) => ('\r' :: xs, r)
        else if e == 't' then
          (parseStrChars rest).map fun (xs, r) => ('\t' :: xs, r)
        else if e == 'u' then
          match rest with
          | a :: b :: d :: f :: rest' =>
            match jsonHex a, jsonHex b, jsonHex d, jsonHex f with
            | some w, some x, some y, some z =>
              if w * 4096 + x * 256 + y * 16 + z < 0x110000 then
                (parseStrChars rest').map fun (xs, r) =>
                  (Char.ofNat (w * 4096 + x * 256 + y * 16 + z) :: xs, r)
              else
                none
            | _, _, _, _ => none
          | _ => none
        else
          none
    else if c.toNat < 0x20 then
      none
    else
      (parseStrChars cs).map fun (xs, r) => (c :: xs, r)

private theorem parseStr_quote (rest : List Char) :
    parseStrChars ('\\' :: '"' :: rest) =
      (parseStrChars rest).map (fun (xs, r) => ('"' :: xs, r)) := by
  conv => lhs; unfold parseStrChars
  rw [ite_eq_right (by simp)]
  rw [ite_eq_left (by native_decide : ('\\' == '\\') = true)]
  dsimp

private theorem parseStr_backslash (rest : List Char) :
    parseStrChars ('\\' :: '\\' :: rest) =
      (parseStrChars rest).map (fun (xs, r) => ('\\' :: xs, r)) := by
  conv => lhs; unfold parseStrChars
  rw [ite_eq_right (by simp)]
  rw [ite_eq_left (by native_decide : ('\\' == '\\') = true)]
  dsimp

private theorem parseStr_nl (rest : List Char) :
    parseStrChars ('\\' :: 'n' :: rest) =
      (parseStrChars rest).map (fun (xs, r) => ('\n' :: xs, r)) := by
  conv => lhs; unfold parseStrChars
  rw [ite_eq_right (by simp)]
  rw [ite_eq_left (by native_decide : ('\\' == '\\') = true)]
  dsimp

private theorem parseStr_cr (rest : List Char) :
    parseStrChars ('\\' :: 'r' :: rest) =
      (parseStrChars rest).map (fun (xs, r) => ('\r' :: xs, r)) := by
  conv => lhs; unfold parseStrChars
  rw [ite_eq_right (by simp)]
  rw [ite_eq_left (by native_decide : ('\\' == '\\') = true)]
  dsimp

private theorem parseStr_tab (rest : List Char) :
    parseStrChars ('\\' :: 't' :: rest) =
      (parseStrChars rest).map (fun (xs, r) => ('\t' :: xs, r)) := by
  conv => lhs; unfold parseStrChars
  rw [ite_eq_right (by simp)]
  rw [ite_eq_left (by native_decide : ('\\' == '\\') = true)]
  dsimp

private theorem parseStr_raw (c : Char) (rest : List Char)
    (hq : (c == '"') = false) (hb : (c == '\\') = false) (hlo : ¬ c.toNat < 0x20) :
    parseStrChars (c :: rest) =
      (parseStrChars rest).map (fun (xs, r) => (c :: xs, r)) := by
  conv => lhs; unfold parseStrChars
  rw [ite_eq_right (by simpa using hq), ite_eq_right (by simpa using hb)]
  simp [hlo]

private theorem parseStr_u (c : Char) (rest : List Char) (hlo : c.toNat < 0x20)
    (hq : (c == '"') = false) (hb : (c == '\\') = false)
    (hn : (c == '\n') = false) (hr : (c == '\r') = false) (ht : (c == '\t') = false) :
    parseStrChars (renderStrChar c ++ rest) =
      (parseStrChars rest).map (fun (xs, r) => (c :: xs, r)) := by
  have hdiv : c.toNat / 16 < 16 := by omega
  have hmod : c.toNat % 16 < 16 := by omega
  have hv0 : jsonHex '0' = some 0 := by native_decide
  have hvy := jsonHex_digitChar (c.toNat / 16) hdiv
  have hvz := jsonHex_digitChar (c.toNat % 16) hmod
  have hsum : 0 * 4096 + 0 * 256 + (c.toNat / 16) * 16 + c.toNat % 16 = c.toNat := by
    have h := Nat.div_add_mod c.toNat 16
    omega
  unfold renderStrChar
  rw [ite_eq_right (by simpa using hq)]
  rw [ite_eq_right (by simpa using hb)]
  rw [ite_eq_right (by simpa using hn)]
  rw [ite_eq_right (by simpa using hr)]
  rw [ite_eq_right (by simpa using ht)]
  rw [ite_eq_left hlo]
  rw [show ['\\', 'u', '0', '0', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)] ++ rest =
      '\\' :: 'u' :: '0' :: '0' :: Nat.digitChar (c.toNat / 16) ::
        Nat.digitChar (c.toNat % 16) :: rest by simp [List.cons_append]]
  conv => lhs; unfold parseStrChars
  dsimp
  rw [hv0, hvy, hvz]
  dsimp
  have hlt : 0 * 4096 + 0 * 256 + (c.toNat / 16) * 16 + c.toNat % 16 < 0x110000 := by omega
  rw [ite_eq_left hlt]
  have hcode : 0 + c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by
    rw [Nat.zero_add, Nat.mul_comm]
    exact Nat.div_add_mod c.toNat 16
  rw [hcode]
  simp [Char.ofNat_toNat]

private theorem parseStr_one (c : Char) (rest : List Char) :
    parseStrChars (renderStrChar c ++ rest) =
      (parseStrChars rest).map (fun (xs, r) => (c :: xs, r)) := by
  cases hq : c == '"' with
  | true =>
    have hc : c = '"' := beq_iff_eq.mp hq
    subst hc
    unfold renderStrChar
    rw [ite_eq_left (by simp)]
    simpa [List.cons_append] using parseStr_quote rest
  | false =>
    cases hb : c == '\\' with
    | true =>
      have hc : c = '\\' := beq_iff_eq.mp hb
      subst hc
      unfold renderStrChar
      rw [ite_eq_right (by simp), ite_eq_left (by simp)]
      simpa [List.cons_append] using parseStr_backslash rest
    | false =>
      cases hn : c == '\n' with
      | true =>
        have hc : c = '\n' := beq_iff_eq.mp hn
        subst hc
        unfold renderStrChar
        rw [ite_eq_right (by simp), ite_eq_right (by simp),
          ite_eq_left (by simp)]
        simpa [List.cons_append] using parseStr_nl rest
      | false =>
        cases hr : c == '\r' with
        | true =>
          have hc : c = '\r' := beq_iff_eq.mp hr
          subst hc
          unfold renderStrChar
          rw [ite_eq_right (by simp), ite_eq_right (by simp),
            ite_eq_right (by simp), ite_eq_left (by simp)]
          simpa [List.cons_append] using parseStr_cr rest
        | false =>
          cases ht : c == '\t' with
          | true =>
            have hc : c = '\t' := beq_iff_eq.mp ht
            subst hc
            unfold renderStrChar
            rw [ite_eq_right (by simp), ite_eq_right (by simp),
              ite_eq_right (by simp), ite_eq_right (by simp),
              ite_eq_left (by simp)]
            simpa [List.cons_append] using parseStr_tab rest
          | false =>
            by_cases hlo : c.toNat < 0x20
            · exact parseStr_u c rest hlo hq hb hn hr ht
            · unfold renderStrChar
              rw [ite_eq_right (by simpa using hq), ite_eq_right (by simpa using hb),
                ite_eq_right (by simpa using hn), ite_eq_right (by simpa using hr),
                ite_eq_right (by simpa using ht), ite_eq_right hlo]
              simpa [List.cons_append] using parseStr_raw c rest hq hb hlo

theorem parseStr_chars (cs rest : List Char) :
    parseStrChars (cs.flatMap renderStrChar ++ ('"' :: rest)) = some (cs, rest) := by
  induction cs generalizing rest with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append]
    conv => lhs; unfold parseStrChars
    rw [ite_eq_left (beq_self_eq_true '"')]
  | cons c cs ih =>
    rw [List.flatMap_cons, List.append_assoc, parseStr_one c (cs.flatMap renderStrChar ++ ('"' :: rest))]
    rw [ih]
    rfl

def foldDigits (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => foldDigits (acc * 10 + (c.toNat - 48)) cs

def parseDigits (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
    if c.isDigit then
      parseDigits (acc * 10 + (c.toNat - 48)) cs
    else
      (acc, c :: cs)

private theorem foldDigits_append (acc : Nat) (as bs : List Char) :
    foldDigits acc (as ++ bs) = foldDigits (foldDigits acc as) bs := by
  induction as generalizing acc with
  | nil =>
    simp only [List.nil_append]
    unfold foldDigits
    rfl
  | cons c as ih =>
    rw [List.cons_append]
    have hacc : foldDigits acc (c :: as) = foldDigits (acc * 10 + (c.toNat - 48)) as := by
      conv => lhs; unfold foldDigits
    rw [hacc]
    conv => lhs; unfold foldDigits
    exact ih (acc * 10 + (c.toNat - 48))

private theorem fold_toDigits (n : Nat) : foldDigits 0 (Nat.toDigits 10 n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide : 1 < 10)]
    by_cases hlt : n < 10
    · rw [ite_eq_left hlt]
      unfold foldDigits
      unfold foldDigits
      simp [Nat.toNat_digitChar_sub_48_of_lt_ten hlt]
    · rw [ite_eq_right hlt]
      have hdiv : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      rw [foldDigits_append, ih (n / 10) hdiv]
      unfold foldDigits
      unfold foldDigits
      rw [Nat.toNat_digitChar_sub_48_of_lt_ten (Nat.mod_lt n (by decide))]
      omega

private theorem parseDigits_append (acc : Nat) (as rest : List Char)
    (h : ∀ c ∈ as, c.isDigit = true) :
    parseDigits acc (as ++ rest) = parseDigits (foldDigits acc as) rest := by
  induction as generalizing acc with
  | nil =>
    simp only [List.nil_append]
    unfold foldDigits
    rfl
  | cons c as ih =>
    have hc : c.isDigit = true := h c (by simp)
    rw [List.cons_append]
    conv => lhs; unfold parseDigits
    rw [ite_eq_left (by simpa using hc)]
    have hacc : foldDigits acc (c :: as) = foldDigits (acc * 10 + (c.toNat - 48)) as := by
      conv => lhs; unfold foldDigits
    rw [hacc]
    exact ih (acc * 10 + (c.toNat - 48)) (fun d hd => h d (by simp [hd]))

def nonDigit : List Char → Bool
  | [] => true
  | c :: _ => !c.isDigit

private theorem parseDigits_done (acc : Nat) (rest : List Char) (h : nonDigit rest = true) :
    parseDigits acc rest = (acc, rest) := by
  cases rest with
  | nil =>
    unfold parseDigits
    rfl
  | cons c cs =>
    have hc : c.isDigit = false := by
      simpa [nonDigit, Bool.not_eq_true] using h
    conv => lhs; unfold parseDigits
    rw [ite_eq_right (by simpa using hc)]

private theorem toDigits_pos_head (n : Nat) (hn : 0 < n) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ (c == '0') = false ∧ c.isDigit = true ∧
      (∀ d ∈ cs, d.isDigit = true) ∧ foldDigits (c.toNat - 48) cs = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide : 1 < 10)]
    by_cases hlt : n < 10
    · rw [ite_eq_left hlt]
      refine ⟨n.digitChar, [], rfl, ?_, ?_, ?_, ?_⟩
      · simp [Nat.digitChar_eq_zero]
        omega
      · simp [Nat.isDigit_digitChar, hlt]
      · intro d hd; cases hd
      · unfold foldDigits
        simp [Nat.toNat_digitChar_sub_48_of_lt_ten hlt]
    · rw [ite_eq_right hlt]
      have hpos : 0 < n / 10 := by omega
      have hdiv : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      rcases ih (n / 10) hdiv hpos with ⟨c, cs, heq, hz, hd, hall, hfold⟩
      refine ⟨c, cs ++ [Nat.digitChar (n % 10)], ?_, hz, hd, ?_, ?_⟩
      · simp [heq, List.cons_append]
      · intro d hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hall d hm
        · obtain rfl := List.mem_singleton.mp hm
          simpa [Nat.isDigit_digitChar] using Nat.mod_lt n (by decide : 0 < 10)
      · rw [foldDigits_append, hfold]
        conv => lhs; unfold foldDigits
        unfold foldDigits
        rw [Nat.toNat_digitChar_sub_48_of_lt_ten (Nat.mod_lt n (by decide))]
        omega

def parsePos : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs =>
    if c == '0' then
      match cs with
      | [] => some (0, [])
      | d :: ds => if d.isDigit then none else some (0, d :: ds)
    else if c.isDigit then
      some (parseDigits (c.toNat - 48) cs)
    else
      none

private theorem parsePos_toDigits (n : Nat) (rest : List Char) (hnd : nonDigit rest = true) :
    parsePos (Nat.toDigits 10 n ++ rest) = some (n, rest) := by
  cases n with
  | zero =>
    simp only [Nat.toDigits_zero, List.cons_append]
    conv => lhs; unfold parsePos
    dsimp
    cases rest with
    | nil => rfl
    | cons d ds =>
      have hd : d.isDigit = false := by
        simpa [nonDigit, Bool.not_eq_true] using hnd
      dsimp
      rw [ite_eq_right (by simpa using hd)]
  | succ n =>
    rcases toDigits_pos_head (n + 1) (by omega) with ⟨c, cs, heq, hz, hd, hall, hfold⟩
    have hlist : Nat.toDigits 10 (n + 1) ++ rest = c :: (cs ++ rest) := by
      simp [heq, List.cons_append]
    rw [hlist]
    conv => lhs; unfold parsePos
    dsimp
    rw [ite_eq_right (by simpa using hz)]
    rw [ite_eq_left (by simpa using hd)]
    rw [parseDigits_append (c.toNat - 48) cs rest hall, hfold]
    rw [parseDigits_done (n + 1) rest hnd]

def parseInt : List Char → Option (Int × List Char)
  | [] => none
  | c :: cs =>
    if c == '-' then
      match parsePos cs with
      | none => none
      | some (k, rest) => if k == 0 then none else some (.negSucc (k - 1), rest)
    else
      match parsePos (c :: cs) with
      | none => none
      | some (k, rest) => some (.ofNat k, rest)

def renderInt : Int → List Char
  | .ofNat n => Nat.toDigits 10 n
  | .negSucc n => '-' :: Nat.toDigits 10 (n + 1)

private theorem digit_ne (c d : Char) (h : c.isDigit = true) (hd : d.isDigit = false) :
    (c == d) = false := by
  cases hcd : c == d with
  | false => rfl
  | true =>
    have he := beq_iff_eq.mp hcd
    subst he
    rw [hd] at h
    cases h

private theorem toDigits_head (n : Nat) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c.isDigit = true := by
  have hlen := Nat.length_toDigits_pos (b := 10) (n := n)
  cases h : Nat.toDigits 10 n with
  | nil => simp [h] at hlen
  | cons c cs =>
    have hmem : c ∈ Nat.toDigits 10 n := by
      rw [h]
      exact List.mem_cons_self
    exact ⟨c, cs, rfl, Nat.isDigit_of_mem_toDigits (by decide) (by decide) hmem⟩

private theorem parseInt_render (n : Int) (rest : List Char) (hnd : nonDigit rest = true) :
    parseInt (renderInt n ++ rest) = some (n, rest) := by
  cases n with
  | ofNat k =>
    rcases toDigits_head k with ⟨c, cs, heq, hd⟩
    have hlist : renderInt (.ofNat k) ++ rest = c :: (cs ++ rest) := by
      simp [renderInt, heq, List.cons_append]
    have hne : (c == '-') = false := digit_ne c '-' hd (by native_decide)
    rw [hlist]
    conv => lhs; unfold parseInt
    dsimp
    rw [ite_eq_right (by simpa using hne)]
    have hback : c :: (cs ++ rest) = Nat.toDigits 10 k ++ rest := by
      simp [heq, List.cons_append]
    rw [hback, parsePos_toDigits k rest hnd]
  | negSucc k =>
    have hlist : renderInt (.negSucc k) ++ rest =
        '-' :: (Nat.toDigits 10 (k + 1) ++ rest) := by
      simp [renderInt, List.cons_append]
    rw [hlist]
    conv => lhs; unfold parseInt
    dsimp
    rw [parsePos_toDigits (k + 1) rest hnd]
    dsimp

def isWs (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

def skipWs : List Char → List Char
  | [] => []
  | c :: cs => if isWs c then skipWs cs else c :: cs

def takeWord : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, c :: rest => if c == p then takeWord ps rest else none

private theorem skipWs_cons (c : Char) (cs : List Char) (h : isWs c = false) :
    skipWs (c :: cs) = c :: cs := by
  conv => lhs; unfold skipWs
  simp [h]

private theorem takeWord_append (pre rest : List Char) :
    takeWord pre (pre ++ rest) = some rest := by
  induction pre generalizing rest with
  | nil => unfold takeWord; rfl
  | cons p ps ih =>
    rw [List.cons_append]
    conv => lhs; unfold takeWord
    rw [beq_self_eq_true p]
    exact ih rest

private theorem takeWord_miss (p : Char) (ps : List Char) (c : Char) (cs : List Char)
    (h : (c == p) = false) : takeWord (p :: ps) (c :: cs) = none := by
  conv => lhs; unfold takeWord
  simp [h]

mutual
def parseValue : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match takeWord ['n', 'u', 'l', 'l'] (skipWs cs) with
    | some rest => some (.null, rest)
    | none =>
      match takeWord ['t', 'r', 'u', 'e'] (skipWs cs) with
      | some rest => some (.bool true, rest)
      | none =>
        match takeWord ['f', 'a', 'l', 's', 'e'] (skipWs cs) with
        | some rest => some (.bool false, rest)
        | none =>
          match skipWs cs with
          | [] => none
          | c :: rest =>
            if c == '"' then
              match parseStrChars rest with
              | some (chars, rest') => some (.str (String.ofList chars), rest')
              | none => none
            else if c == '[' then
              parseArr fuel rest
            else if c == '{' then
              parseObj fuel rest
            else
              match parseInt (c :: rest) with
              | some (n, rest') => some (.num n, rest')
              | none => none
termination_by fuel cs => (fuel, 0, cs.length)

def parseArr : Nat → List Char → Option (Json × List Char)
  | _, [] => none
  | fuel, c :: rest =>
    if isWs c then
      parseArr fuel rest
    else if c == ']' then
      some (.arr [], rest)
    else
      match parseValue fuel (c :: rest) with
      | none => none
      | some (j, after) => parseArrMore fuel [j] after
termination_by fuel cs => (fuel, 2, cs.length)

def parseArrMore : Nat → List Json → List Char → Option (Json × List Char)
  | _, _, [] => none
  | fuel, acc, c :: rest =>
    if isWs c then
      parseArrMore fuel acc rest
    else if c == ']' then
      some (.arr acc, rest)
    else if c == ',' then
      match fuel with
      | 0 => none
      | n + 1 =>
        match parseValue n (skipWs rest) with
        | none => none
        | some (j, after) => parseArrMore n (acc ++ [j]) after
    else
      none
termination_by fuel _acc cs => (fuel, 1, cs.length)

def parseObj : Nat → List Char → Option (Json × List Char)
  | _, [] => none
  | fuel, c :: rest =>
    if isWs c then
      parseObj fuel rest
    else if c == '}' then
      some (.obj [], rest)
    else
      match parseValue fuel (c :: rest) with
      | some (.str key, after) => parseColon fuel key [] after
      | _ => none
termination_by fuel cs => (fuel, 5, cs.length)

def parseColon : Nat → String → List (String × Json) → List Char → Option (Json × List Char)
  | _, _, _, [] => none
  | fuel, key, acc, c :: rest =>
    if isWs c then
      parseColon fuel key acc rest
    else if c == ':' then
      match fuel with
      | 0 => none
      | n + 1 =>
        match parseValue n (skipWs rest) with
        | none => none
        | some (v, after) => parseTail n (acc ++ [(key, v)]) after
    else
      none
termination_by fuel _key _acc cs => (fuel, 4, cs.length)

def parseTail : Nat → List (String × Json) → List Char → Option (Json × List Char)
  | _, _, [] => none
  | fuel, acc, c :: rest =>
    if isWs c then
      parseTail fuel acc rest
    else if c == '}' then
      some (.obj acc, rest)
    else if c == ',' then
      match fuel with
      | 0 => none
      | n + 1 =>
        match parseValue n (skipWs rest) with
        | some (.str key, after) => parseColon n key acc after
        | _ => none
    else
      none
termination_by fuel _acc cs => (fuel, 3, cs.length)
end

mutual
def renderChars : Json → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => renderInt n
  | .str s => renderStr s
  | .arr xs => '[' :: (renderElems xs ++ [']'])
  | .obj fs => '{' :: (renderFields fs ++ ['}'])

def renderElems : List Json → List Char
  | [] => []
  | j :: js => renderChars j ++ renderGap js

def renderGap : List Json → List Char
  | [] => []
  | j :: js => ',' :: (renderChars j ++ renderGap js)

def renderFields : List (String × Json) → List Char
  | [] => []
  | (k, v) :: fs => renderStr k ++ (':' :: (renderChars v ++ renderCont fs))

def renderCont : List (String × Json) → List Char
  | [] => []
  | (k, v) :: fs => ',' :: (renderStr k ++ (':' :: (renderChars v ++ renderCont fs)))
end

def render (j : Json) : String :=
  String.ofList (renderChars j)

def parse (s : String) : Option Json :=
  match parseValue s.toList.length s.toList with
  | some (j, []) => some j
  | _ => none

private def trimRight (cs : List Char) : List Char :=
  cs.reverse.dropWhile (· == ' ') |>.reverse

private def mediaChars (s : String) : List Char :=
  trimRight (s.toList.takeWhile (· != ';'))

def isJsonMedia (s : String) : Bool :=
  canon (String.ofList (mediaChars s)) == canon "application/json"

def jsonContentType : Field where
  name := HeaderName.contentType
  value := ⟨"application/json", by native_decide⟩

private def jsize : Json → Nat
  | .null => 0
  | .bool _ => 0
  | .num _ => 0
  | .str _ => 0
  | .arr (j :: js) => Nat.succ (jsize j + jsize (.arr js))
  | .arr [] => 1
  | .obj ((_, v) :: fs) => Nat.succ (jsize v + jsize (.obj fs))
  | .obj [] => 1
termination_by j => sizeOf j

private theorem mem_lt_arr (j : Json) (xs : List Json) (h : j ∈ xs) :
    jsize j < jsize (.arr xs) := by
  induction xs with
  | nil => cases h
  | cons k ks ih =>
    cases h with
    | head =>
      conv => rhs; unfold jsize
      omega
    | tail _ hm =>
      have hk := ih hm
      conv => rhs; unfold jsize
      omega

private theorem mem_lt_obj (p : String × Json) (fs : List (String × Json)) (h : p ∈ fs) :
    jsize p.2 < jsize (.obj fs) := by
  induction fs with
  | nil => cases h
  | cons q qs ih =>
    cases h with
    | head =>
      conv => rhs; unfold jsize
      omega
    | tail _ hm =>
      have hk := ih hm
      conv => rhs; unfold jsize
      omega

private theorem render_cons (j : Json) :
    ∃ c cs, renderChars j = c :: cs ∧ isWs c = false ∧ (c == ']') = false := by
  cases j with
  | null => exact ⟨'n', ['u', 'l', 'l'], rfl, by native_decide, by native_decide⟩
  | bool b =>
    cases b with
    | true => exact ⟨'t', ['r', 'u', 'e'], rfl, by native_decide, by native_decide⟩
    | false => exact ⟨'f', ['a', 'l', 's', 'e'], rfl, by native_decide, by native_decide⟩
  | num n =>
    cases n with
    | ofNat k =>
      rcases toDigits_head k with ⟨c, cs, heq, hd⟩
      refine ⟨c, cs, by simp [renderChars, renderInt, heq], ?_, ?_⟩
      · unfold isWs
        simp [digit_ne c ' ' hd (by native_decide), digit_ne c '\n' hd (by native_decide),
          digit_ne c '\r' hd (by native_decide), digit_ne c '\t' hd (by native_decide)]
      · exact digit_ne c ']' hd (by native_decide)
    | negSucc k =>
      exact ⟨'-', Nat.toDigits 10 (k + 1), by simp [renderChars, renderInt],
        by native_decide, by native_decide⟩
  | str s =>
    exact ⟨'"', s.toList.flatMap renderStrChar ++ ['"'], by simp [renderChars, renderStr],
      by native_decide, by native_decide⟩
  | arr xs =>
    exact ⟨'[', renderElems xs ++ [']'], by simp [renderChars], by native_decide, by native_decide⟩
  | obj fs =>
    exact ⟨'{', renderFields fs ++ ['}'], by simp [renderChars], by native_decide, by native_decide⟩

private theorem gap_nonDigit (xs : List Json) (rest : List Char) :
    nonDigit (renderGap xs ++ (']' :: rest)) = true := by
  cases xs with
  | nil =>
    simp [renderGap, nonDigit]
  | cons _ _ =>
    simp [renderGap, nonDigit]

private theorem cont_nonDigit (fs : List (String × Json)) (rest : List Char) :
    nonDigit (renderCont fs ++ ('}' :: rest)) = true := by
  cases fs with
  | nil =>
    simp [renderCont, nonDigit]
  | cons _ _ =>
    simp [renderCont, nonDigit]

private theorem words_of (c : Char) (cs : List Char)
    (hn : (c == 'n') = false) (ht : (c == 't') = false) (hf : (c == 'f') = false) :
    takeWord ['n', 'u', 'l', 'l'] (c :: cs) = none ∧
      takeWord ['t', 'r', 'u', 'e'] (c :: cs) = none ∧
      takeWord ['f', 'a', 'l', 's', 'e'] (c :: cs) = none :=
  ⟨takeWord_miss _ _ _ _ hn, takeWord_miss _ _ _ _ ht, takeWord_miss _ _ _ _ hf⟩

private theorem parse_null (rest : List Char) (fuel : Nat)
    (hf : (['n', 'u', 'l', 'l']).length ≤ fuel) :
    parseValue fuel (['n', 'u', 'l', 'l'] ++ rest) = some (.null, rest) := by
  cases fuel with
  | zero =>
    simp [List.length_cons, List.length_nil] at hf
  | succ fuel =>
    conv => lhs; unfold parseValue
    have hlist : ['n', 'u', 'l', 'l'] ++ rest = 'n' :: ('u' :: 'l' :: 'l' :: rest) := by
      simp
    rw [hlist, skipWs_cons 'n' _ (by native_decide)]
    have hword : takeWord ['n', 'u', 'l', 'l'] ('n' :: 'u' :: 'l' :: 'l' :: rest) = some rest := by
      simpa using takeWord_append ['n', 'u', 'l', 'l'] rest
    rw [hword]

private theorem parse_true (rest : List Char) (fuel : Nat)
    (hf : (['t', 'r', 'u', 'e']).length ≤ fuel) :
    parseValue fuel (['t', 'r', 'u', 'e'] ++ rest) = some (.bool true, rest) := by
  cases fuel with
  | zero =>
    simp [List.length_cons, List.length_nil] at hf
  | succ fuel =>
    conv => lhs; unfold parseValue
    have hlist : ['t', 'r', 'u', 'e'] ++ rest = 't' :: ('r' :: 'u' :: 'e' :: rest) := by simp
    rw [hlist, skipWs_cons 't' _ (by native_decide)]
    have hmiss := takeWord_miss 'n' ['u', 'l', 'l'] 't' ('r' :: 'u' :: 'e' :: rest) (by native_decide)
    rw [hmiss]
    dsimp
    have hword : takeWord ['t', 'r', 'u', 'e'] ('t' :: 'r' :: 'u' :: 'e' :: rest) = some rest := by
      simpa using takeWord_append ['t', 'r', 'u', 'e'] rest
    rw [hword]

private theorem parse_false (rest : List Char) (fuel : Nat)
    (hf : (['f', 'a', 'l', 's', 'e']).length ≤ fuel) :
    parseValue fuel (['f', 'a', 'l', 's', 'e'] ++ rest) = some (.bool false, rest) := by
  cases fuel with
  | zero =>
    simp [List.length_cons, List.length_nil] at hf
  | succ fuel =>
    conv => lhs; unfold parseValue
    have hlist : ['f', 'a', 'l', 's', 'e'] ++ rest =
        'f' :: ('a' :: 'l' :: 's' :: 'e' :: rest) := by simp
    rw [hlist, skipWs_cons 'f' _ (by native_decide)]
    have hn := takeWord_miss 'n' ['u', 'l', 'l'] 'f'
      ('a' :: 'l' :: 's' :: 'e' :: rest) (by native_decide)
    have ht := takeWord_miss 't' ['r', 'u', 'e'] 'f'
      ('a' :: 'l' :: 's' :: 'e' :: rest) (by native_decide)
    rw [hn]
    dsimp
    rw [ht]
    dsimp
    have hword :
        takeWord ['f', 'a', 'l', 's', 'e'] ('f' :: 'a' :: 'l' :: 's' :: 'e' :: rest) = some rest := by
      simpa using takeWord_append ['f', 'a', 'l', 's', 'e'] rest
    rw [hword]

private theorem parse_str (s : String) (rest : List Char) (fuel : Nat)
    (hf : (renderStr s).length ≤ fuel) :
    parseValue fuel (renderStr s ++ rest) = some (.str s, rest) := by
  have hlist : renderStr s ++ rest =
      '"' :: (s.toList.flatMap renderStrChar ++ ('"' :: rest)) := by
    simp [renderStr, List.append_assoc]
  cases fuel with
  | zero =>
    simp [renderStr, List.length_cons, List.length_nil] at hf
  | succ fuel =>
    conv => lhs; unfold parseValue
    rw [hlist, skipWs_cons '"' _ (by native_decide)]
    have hmiss := words_of '"' (s.toList.flatMap renderStrChar ++ ('"' :: rest))
      (by native_decide) (by native_decide) (by native_decide)
    rw [hmiss.1]
    dsimp
    rw [hmiss.2.1]
    dsimp
    rw [hmiss.2.2]
    dsimp
    rw [parseStr_chars s.toList rest]
    simp [String.ofList_toList]

private theorem num_head (n : Int) :
    ∃ c cs, renderInt n = c :: cs ∧ isWs c = false ∧ (c == 'n') = false ∧
      (c == 't') = false ∧ (c == 'f') = false ∧ (c == '"') = false ∧
      (c == '[') = false ∧ (c == '{') = false := by
  cases n with
  | ofNat k =>
    rcases toDigits_head k with ⟨c, cs, heq, hd⟩
    refine ⟨c, cs, by simp [renderInt, heq], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold isWs
      simp [digit_ne c ' ' hd (by native_decide), digit_ne c '\n' hd (by native_decide),
        digit_ne c '\r' hd (by native_decide), digit_ne c '\t' hd (by native_decide)]
    · exact digit_ne c 'n' hd (by native_decide)
    · exact digit_ne c 't' hd (by native_decide)
    · exact digit_ne c 'f' hd (by native_decide)
    · exact digit_ne c '"' hd (by native_decide)
    · exact digit_ne c '[' hd (by native_decide)
    · exact digit_ne c '{' hd (by native_decide)
  | negSucc k =>
    exact ⟨'-', Nat.toDigits 10 (k + 1), by simp [renderInt], by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide⟩

private theorem parse_num (n : Int) (rest : List Char) (fuel : Nat)
    (hnd : nonDigit rest = true) (hf : (renderInt n).length ≤ fuel) :
    parseValue fuel (renderInt n ++ rest) = some (.num n, rest) := by
  rcases num_head n with ⟨c, cs, heq, hws, hn, ht, hf', hq, hb, ho⟩
  have hlist : renderInt n ++ rest = c :: (cs ++ rest) := by
    simp [heq, List.cons_append]
  cases fuel with
  | zero =>
    simp [heq, List.length_cons] at hf
  | succ fuel =>
    conv => lhs; unfold parseValue
    rw [hlist, skipWs_cons c _ hws]
    rw [takeWord_miss 'n' ['u', 'l', 'l'] c (cs ++ rest) hn,
      takeWord_miss 't' ['r', 'u', 'e'] c (cs ++ rest) ht,
      takeWord_miss 'f' ['a', 'l', 's', 'e'] c (cs ++ rest) hf']
    dsimp
    rw [ite_eq_right (by simpa using hq), ite_eq_right (by simpa using hb),
      ite_eq_right (by simpa using ho)]
    have hback : c :: (cs ++ rest) = renderInt n ++ rest := by
      simp [heq, List.cons_append]
    rw [hback, parseInt_render n rest hnd]

private theorem skipWs_render (j : Json) (rest : List Char) :
    skipWs (renderChars j ++ rest) = renderChars j ++ rest := by
  rcases render_cons j with ⟨c, cs, heq, hws, _⟩
  rw [show renderChars j ++ rest = c :: (cs ++ rest) by simp [heq, List.cons_append]]
  exact skipWs_cons c _ hws

private theorem skipWs_str (s : String) (rest : List Char) :
    skipWs (renderStr s ++ rest) = renderStr s ++ rest := by
  rw [show renderStr s ++ rest =
      '"' :: (s.toList.flatMap renderStrChar ++ ('"' :: rest)) by simp [renderStr, List.append_assoc]]
  exact skipWs_cons '"' _ (by native_decide)

private theorem parseArrMore_go (acc xs : List Json) (rest : List Char) (fuel : Nat)
    (ih : ∀ j ∈ xs, ∀ (rest : List Char) (fuel : Nat),
      nonDigit rest = true → (renderChars j ++ rest).length ≤ fuel →
      parseValue fuel (renderChars j ++ rest) = some (j, rest))
    (hf : (renderGap xs ++ (']' :: rest)).length ≤ fuel) :
    parseArrMore fuel acc (renderGap xs ++ (']' :: rest)) =
      some (.arr (acc ++ xs), rest) := by
  induction xs generalizing acc fuel with
  | nil =>
    simp only [renderGap, List.nil_append]
    conv => lhs; unfold parseArrMore
    dsimp
    rw [ite_eq_right (by simpa using (by native_decide : isWs ']' = false))]
    simp
  | cons j js ihxs =>
    have hlist : renderGap (j :: js) ++ (']' :: rest) =
        ',' :: (renderChars j ++ (renderGap js ++ (']' :: rest))) := by
      simp [renderGap, List.append_assoc, List.cons_append]
    cases fuel with
    | zero =>
      rw [hlist] at hf
      simp [List.length_cons] at hf
    | succ n =>
      rw [hlist]
      conv => lhs; unfold parseArrMore
      dsimp
      rw [ite_eq_right (by simpa using (by native_decide : isWs ',' = false))]
      rw [skipWs_render j (renderGap js ++ (']' :: rest))]
      have hlen : (renderChars j ++ (renderGap js ++ (']' :: rest))).length ≤ n := by
        rw [hlist, List.length_cons] at hf
        exact Nat.le_of_succ_le_succ hf
      have htail : (renderGap js ++ (']' :: rest)).length ≤ n := by
        rw [List.length_append] at hlen
        exact Nat.le_trans (Nat.le_add_left _ _) hlen
      rw [ih j (by simp) (renderGap js ++ (']' :: rest)) n (gap_nonDigit js rest) hlen]
      have hmore := ihxs (acc ++ [j]) n (fun k hk => ih k (List.mem_cons_of_mem _ hk)) htail
      simpa [List.append_assoc, List.cons_append] using hmore

private theorem parseArr_go (xs : List Json) (rest : List Char) (fuel : Nat)
    (ih : ∀ j ∈ xs, ∀ (rest : List Char) (fuel : Nat),
      nonDigit rest = true → (renderChars j ++ rest).length ≤ fuel →
      parseValue fuel (renderChars j ++ rest) = some (j, rest))
    (hf : (renderElems xs ++ (']' :: rest)).length ≤ fuel) :
    parseArr fuel (renderElems xs ++ (']' :: rest)) = some (.arr xs, rest) := by
  cases xs with
  | nil =>
    simp only [renderElems, List.nil_append]
    conv => lhs; unfold parseArr
    dsimp
    rw [ite_eq_right (by simpa using (by native_decide : isWs ']' = false))]
  | cons j js =>
    rcases render_cons j with ⟨c, cs, heq, hws, hbr⟩
    have hlen : (renderChars j ++ (renderGap js ++ (']' :: rest))).length ≤ fuel := by
      simpa [renderElems, List.append_assoc] using hf
    have htail : (renderGap js ++ (']' :: rest)).length ≤ fuel := by
      rw [List.length_append] at hlen
      exact Nat.le_trans (Nat.le_add_left _ _) hlen
    have hlist : renderElems (j :: js) ++ (']' :: rest) =
        c :: (cs ++ (renderGap js ++ (']' :: rest))) := by
      simp [renderElems, heq, List.append_assoc, List.cons_append]
    rw [hlist]
    conv => lhs; unfold parseArr
    rw [ite_eq_right (by simpa using hws)]
    rw [ite_eq_right (by simpa using hbr)]
    rw [show c :: (cs ++ (renderGap js ++ (']' :: rest))) =
        renderChars j ++ (renderGap js ++ (']' :: rest)) by
      simp [heq, List.cons_append]]
    rw [ih j (by simp) (renderGap js ++ (']' :: rest)) fuel (gap_nonDigit js rest) hlen]
    dsimp
    have hmore := parseArrMore_go [j] js rest fuel (fun k hk => ih k (by simp [hk])) htail
    simpa [List.append_assoc, List.cons_append] using hmore

private theorem parseColon_go (k : String) (v : Json) (ps : List (String × Json))
    (acc : List (String × Json)) (rest : List Char) (fuel : Nat)
    (ihv : ∀ (rest : List Char) (fuel : Nat), nonDigit rest = true →
      (renderChars v ++ rest).length ≤ fuel →
      parseValue fuel (renderChars v ++ rest) = some (v, rest))
    (iht : ∀ (acc : List (String × Json)) (fuel : Nat),
      (renderCont ps ++ ('}' :: rest)).length ≤ fuel →
      parseTail fuel acc (renderCont ps ++ ('}' :: rest)) = some (.obj (acc ++ ps), rest))
    (hf : (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))).length ≤ fuel) :
    parseColon fuel k acc (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))) =
      some (.obj (acc ++ ((k, v) :: ps)), rest) := by
  cases fuel with
  | zero =>
    simp [List.length_cons] at hf
  | succ n =>
    conv => lhs; unfold parseColon
    dsimp
    rw [ite_eq_right (by simpa using (by native_decide : isWs ':' = false))]
    rw [skipWs_render v (renderCont ps ++ ('}' :: rest))]
    have hlen : (renderChars v ++ (renderCont ps ++ ('}' :: rest))).length ≤ n := by
      rw [List.length_cons] at hf
      exact Nat.le_of_succ_le_succ hf
    have htail : (renderCont ps ++ ('}' :: rest)).length ≤ n := by
      rw [List.length_append] at hlen
      exact Nat.le_trans (Nat.le_add_left _ _) hlen
    rw [ihv (renderCont ps ++ ('}' :: rest)) n (cont_nonDigit ps rest) hlen]
    have h := iht (acc ++ [(k, v)]) n htail
    simpa [List.append_assoc, List.cons_append] using h

private theorem parseTail_go (acc fs : List (String × Json)) (rest : List Char) (fuel : Nat)
    (ih : ∀ p ∈ fs, ∀ (rest : List Char) (fuel : Nat),
      nonDigit rest = true → (renderChars p.2 ++ rest).length ≤ fuel →
      parseValue fuel (renderChars p.2 ++ rest) = some (p.2, rest))
    (hf : (renderCont fs ++ ('}' :: rest)).length ≤ fuel) :
    parseTail fuel acc (renderCont fs ++ ('}' :: rest)) =
      some (.obj (acc ++ fs), rest) := by
  induction fs generalizing acc fuel with
  | nil =>
    simp only [renderCont, List.nil_append]
    conv => lhs; unfold parseTail
    dsimp
    rw [ite_eq_right (by simpa using (by native_decide : isWs '}' = false))]
    simp
  | cons p ps ihf =>
    cases p with
    | mk k v =>
      have hlist : renderCont ((k, v) :: ps) ++ ('}' :: rest) =
          ',' :: (renderStr k ++ (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest))))) := by
        simp [renderCont, List.append_assoc, List.cons_append]
      cases fuel with
      | zero =>
        rw [hlist] at hf
        simp [List.length_cons] at hf
      | succ n =>
        rw [hlist]
        conv => lhs; unfold parseTail
        dsimp
        rw [ite_eq_right (by simpa using (by native_decide : isWs ',' = false))]
        rw [skipWs_str k (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest))))]
        have hwhole : (renderStr k ++
            (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest))))).length ≤ n := by
          rw [hlist, List.length_cons] at hf
          exact Nat.le_of_succ_le_succ hf
        have hlen : (renderStr k).length ≤ n := by
          rw [List.length_append] at hwhole
          exact Nat.le_trans (Nat.le_add_right _ _) hwhole
        have hcol : (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))).length ≤ n := by
          rw [List.length_append] at hwhole
          exact Nat.le_trans (Nat.le_add_left _ _) hwhole
        rw [parse_str k (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))) n hlen]
        have h := parseColon_go k v ps acc rest n
          (fun rest fuel hnd hf => ih (k, v) (by simp) rest fuel hnd hf)
          (fun acc fuel hf => ihf acc fuel (fun q hq => ih q (List.mem_cons_of_mem _ hq)) hf) hcol
        simpa [List.append_assoc, List.cons_append] using h

private theorem parseObj_go (fs : List (String × Json)) (rest : List Char) (fuel : Nat)
    (ih : ∀ p ∈ fs, ∀ (rest : List Char) (fuel : Nat),
      nonDigit rest = true → (renderChars p.2 ++ rest).length ≤ fuel →
      parseValue fuel (renderChars p.2 ++ rest) = some (p.2, rest))
    (hf : (renderFields fs ++ ('}' :: rest)).length ≤ fuel) :
    parseObj fuel (renderFields fs ++ ('}' :: rest)) = some (.obj fs, rest) := by
  cases fs with
  | nil =>
    simp only [renderFields, List.nil_append]
    conv => lhs; unfold parseObj
    dsimp
    rw [ite_eq_right (by simpa using (by native_decide : isWs '}' = false))]
  | cons p ps =>
    cases p with
    | mk k v =>
      have hlist : renderFields ((k, v) :: ps) ++ ('}' :: rest) =
          '"' :: (k.toList.flatMap renderStrChar ++
            ('"' :: (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))))) := by
        simp [renderFields, renderStr, List.append_assoc, List.cons_append]
      rw [hlist]
      conv => lhs; unfold parseObj
      dsimp
      rw [ite_eq_right (by simpa using (by native_decide : isWs '"' = false))]
      rw [show '"' :: (k.toList.flatMap renderStrChar ++
            ('"' :: (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))))) =
          renderStr k ++ (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))) by
        simp [renderStr, List.append_assoc, List.cons_append]]
      have hwhole : (renderStr k ++
          (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest))))).length ≤ fuel := by
        rw [show renderFields ((k, v) :: ps) ++ ('}' :: rest) =
            renderStr k ++ (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))) by
          simp [renderFields, renderStr, List.append_assoc, List.cons_append]] at hf
        exact hf
      have hlen : (renderStr k).length ≤ fuel := by
        rw [List.length_append] at hwhole
        exact Nat.le_trans (Nat.le_add_right _ _) hwhole
      have hcol : (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))).length ≤ fuel := by
        rw [List.length_append] at hwhole
        exact Nat.le_trans (Nat.le_add_left _ _) hwhole
      rw [parse_str k (':' :: (renderChars v ++ (renderCont ps ++ ('}' :: rest)))) fuel hlen]
      have h := parseColon_go k v ps [] rest fuel
        (fun rest fuel hnd hf => ih (k, v) (by simp) rest fuel hnd hf)
        (fun acc fuel hf =>
          parseTail_go acc ps rest fuel (fun q hq => ih q (by simp [hq])) hf) hcol
      simpa using h

private theorem parse_arr_value (xs : List Json) (rest : List Char) (fuel : Nat)
    (ih : ∀ j ∈ xs, ∀ (rest : List Char) (fuel : Nat),
      nonDigit rest = true → (renderChars j ++ rest).length ≤ fuel →
      parseValue fuel (renderChars j ++ rest) = some (j, rest))
    (hf : (renderChars (.arr xs) ++ rest).length ≤ fuel) :
    parseValue fuel (renderChars (.arr xs) ++ rest) = some (.arr xs, rest) := by
  have hlist : renderChars (.arr xs) ++ rest =
      '[' :: (renderElems xs ++ (']' :: rest)) := by
    simp [renderChars, List.append_assoc, List.cons_append]
  cases fuel with
  | zero =>
    simp [renderChars, List.length_cons] at hf
  | succ n =>
    conv => lhs; unfold parseValue
    rw [hlist, skipWs_cons '[' _ (by native_decide)]
    have hmiss := words_of '[' (renderElems xs ++ (']' :: rest))
      (by native_decide) (by native_decide) (by native_decide)
    rw [hmiss.1]
    dsimp
    rw [hmiss.2.1]
    dsimp
    rw [hmiss.2.2]
    dsimp
    exact parseArr_go xs rest n ih (by
      rw [hlist, List.length_cons] at hf
      exact Nat.le_of_succ_le_succ hf)

private theorem parse_obj_value (fs : List (String × Json)) (rest : List Char) (fuel : Nat)
    (ih : ∀ p ∈ fs, ∀ (rest : List Char) (fuel : Nat),
      nonDigit rest = true → (renderChars p.2 ++ rest).length ≤ fuel →
      parseValue fuel (renderChars p.2 ++ rest) = some (p.2, rest))
    (hf : (renderChars (.obj fs) ++ rest).length ≤ fuel) :
    parseValue fuel (renderChars (.obj fs) ++ rest) = some (.obj fs, rest) := by
  have hlist : renderChars (.obj fs) ++ rest =
      '{' :: (renderFields fs ++ ('}' :: rest)) := by
    simp [renderChars, List.append_assoc, List.cons_append]
  cases fuel with
  | zero =>
    simp [renderChars, List.length_cons] at hf
  | succ n =>
    conv => lhs; unfold parseValue
    rw [hlist, skipWs_cons '{' _ (by native_decide)]
    have hmiss := words_of '{' (renderFields fs ++ ('}' :: rest))
      (by native_decide) (by native_decide) (by native_decide)
    rw [hmiss.1]
    dsimp
    rw [hmiss.2.1]
    dsimp
    rw [hmiss.2.2]
    dsimp
    exact parseObj_go fs rest n ih (by
      rw [hlist, List.length_cons] at hf
      exact Nat.le_of_succ_le_succ hf)

theorem parseValue_render : (sz : Nat) → (j : Json) → jsize j ≤ sz →
    (rest : List Char) → (fuel : Nat) → nonDigit rest = true →
    (renderChars j ++ rest).length ≤ fuel →
    parseValue fuel (renderChars j ++ rest) = some (j, rest)
  | _, .null, _, rest, fuel, _, hf => by
    simp only [renderChars, List.length_append] at hf
    exact parse_null rest fuel (by omega)
  | _, .bool true, _, rest, fuel, _, hf => by
    simp only [renderChars, List.length_append] at hf
    exact parse_true rest fuel (by omega)
  | _, .bool false, _, rest, fuel, _, hf => by
    simp only [renderChars, List.length_append] at hf
    exact parse_false rest fuel (by omega)
  | _, .num n, _, rest, fuel, hnd, hf => by
    simp only [renderChars, List.length_append] at hf
    exact parse_num n rest fuel hnd (by omega)
  | _, .str s, _, rest, fuel, _, hf => by
    simp only [renderChars, List.length_append] at hf
    exact parse_str s rest fuel (by omega)
  | 0, .arr xs, hs, _, _, _, _ => by
    cases xs with
    | nil =>
      unfold jsize at hs
      omega
    | cons _ _ =>
      unfold jsize at hs
      omega
  | sz + 1, .arr xs, hs, rest, fuel, _, hf =>
    parse_arr_value xs rest fuel
      (fun k hk rest fuel hnd hf =>
        parseValue_render sz k
          (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (mem_lt_arr k xs hk) hs))
          rest fuel hnd hf) hf
  | 0, .obj fs, hs, _, _, _, _ => by
    cases fs with
    | nil =>
      unfold jsize at hs
      omega
    | cons _ _ =>
      unfold jsize at hs
      omega
  | sz + 1, .obj fs, hs, rest, fuel, _, hf =>
    parse_obj_value fs rest fuel
      (fun p hp rest fuel hnd hf =>
        parseValue_render sz p.2
          (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (mem_lt_obj p fs hp) hs))
          rest fuel hnd hf) hf

/-- Rendering then parsing returns the same value. The text after a rendered
number must not continue the digits; `parse` asks for no trailing text at all. -/
theorem parse_render (j : Json) : parse (render j) = some j := by
  have hnd : nonDigit ([] : List Char) = true := by unfold nonDigit; rfl
  have h := parseValue_render (jsize j) j (Nat.le_refl _) [] (renderChars j).length hnd
    (by simp)
  simp only [List.append_nil] at h
  simp [parse, render, String.toList_ofList, h]

end Json

namespace Http.Request

def readJson (req : Request) : Option Json :=
  match lookup req.headers HeaderName.contentType with
  | none => none
  | some fv =>
    if Json.isJsonMedia fv.value then
      match String.fromUTF8? req.body with
      | none => none
      | some s => Json.parse s
    else
      none

end Http.Request

/-- Status and headers wrap one JSON value.
`Content-Type` is `application/json`, and `Content-Length` is the UTF-8 size of `render j`. -/
def jsonResponse (status : Status) (headers : List Field) (j : Json) : Response where
  status := status
  headers :=
    Json.jsonContentType ::
      contentLengthField (Json.render j).utf8ByteSize ::
        dropContentLength (dropContentType headers)
  body := (Json.render j).toByteArray

/-- The response keeps the given status, keeps every header except `Content-Type` and `Content-Length`, and its body is `Json.render j`. -/
theorem jsonResponse_wraps (status : Status) (headers : List Field) (j : Json) :
    (jsonResponse status headers j).status = status ∧
      (jsonResponse status headers j).headers =
        Json.jsonContentType ::
          contentLengthField (Json.render j).utf8ByteSize ::
            dropContentLength (dropContentType headers) ∧
      (jsonResponse status headers j).body = (Json.render j).toByteArray := by
  simp [jsonResponse]

/-- A request whose body is `doc` and whose `Content-Type` is `application/json`.
The target is `path` rendered at `params`. -/
abbrev onJson {Params : Type} (method : Method) (path : Path Params) (params : Params)
    (doc : Json) : Request where
  method := method
  target := (onPath method path params (Json.render doc).toByteArray).target
  headers := [Json.jsonContentType]
  body := (Json.render doc).toByteArray

theorem onJson_method {Params : Type} (method : Method) (path : Path Params)
    (params : Params) (doc : Json) :
    (onJson method path params doc).method = method := rfl

theorem onJson_match {Params : Type} (path : Path Params) (params : Params)
    (method : Method) (doc : Json) :
    matchSegs path (splitAbs (onJson method path params doc).target.path) = some params :=
  onPath_match path params method (Json.render doc).toByteArray

theorem onJson_miss {ρ σ : Type} (short : Path ρ) (long : Path σ) (params : σ)
    (method : Method) (doc : Json)
    (h : matchSegs short (pathSegs long params) = none) :
    matchSegs short (splitAbs (onJson method long params doc).target.path) = none :=
  onPath_miss short long params method (Json.render doc).toByteArray h

theorem onJson_read {Params : Type} (method : Method) (path : Path Params)
    (params : Params) (doc : Json) :
    (onJson method path params doc).readJson = some doc := by
  have hmedia : Json.isJsonMedia "application/json" = true := by native_decide
  have hname : HeaderName.contentType.eqIgnoreCase HeaderName.contentType = true := by
    native_decide
  have hutf : String.fromUTF8? (Json.render doc).toByteArray = some (Json.render doc) := by
    have h : (Json.render doc).toByteArray.IsValidUTF8 := (Json.render doc).isValidUTF8
    simp [String.fromUTF8?, String.fromUTF8, h]
  simp [Request.readJson, lookup, Json.jsonContentType, hname, hmedia, hutf,
    Json.parse_render]

#guard Json.parse "null" == some .null
#guard Json.parse "true" == some (.bool true)
#guard Json.parse "[1,-2,true,null]" == some (.arr [.num 1, .num (-2), .bool true, .null])
#guard
  match Json.parse "{\"title\":\"buy milk\",\"done\":false}" with
  | some j => j.get "title" == some (.str "buy milk") && j.get "done" == some (.bool false)
  | none => false
#guard Json.isJsonMedia "application/json"
#guard Json.isJsonMedia "application/json; charset=utf-8"
#guard Json.isJsonMedia "Application/JSON"
#guard Json.isJsonMedia "text/plain" == false
#guard
  let body := (Json.render (.arr [.num 1, .num (-2), .bool true, .null])).toByteArray
  let req : Request := {
    method := .post, target := Target.root, headers := [Json.jsonContentType], body := body }
  req.readJson == some (.arr [.num 1, .num (-2), .bool true, .null])
#guard
  let req : Request := {
    method := .post, target := Target.root, headers := [], body := "null".toByteArray }
  req.readJson == none
#guard
  (jsonResponse Status.ok [] (.str "hi")).body == (Json.render (.str "hi")).toByteArray
#guard
  lookup (jsonResponse Status.ok [] (.str "hi")).headers HeaderName.contentType ==
    some Json.jsonContentType.value

end Web
