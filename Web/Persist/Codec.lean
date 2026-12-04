/-
Byte codecs. `load (save a ++ rest)` returns `a` and the leftover bytes.
-/

import Std.Data.String.ToNat

namespace Web

/-- Split `bs` at the first `mark`. The mark is not part of either piece. -/
def splitByte (mark : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: bs =>
    if b = mark then
      some ([], bs)
    else
      match splitByte mark bs with
      | none => none
      | some (pre, rest) => some (b :: pre, rest)

theorem splitByte_mark (mark : UInt8) (pre rest : List UInt8) (h : mark ∉ pre) :
    splitByte mark (pre ++ (mark :: rest)) = some (pre, rest) := by
  induction pre with
  | nil => simp [splitByte]
  | cons b pre ih =>
    have hb : b ≠ mark := by
      intro eq
      exact h (by simp [eq])
    have hpre : mark ∉ pre := by
      intro hm
      exact h (List.mem_cons_of_mem _ hm)
    simp [splitByte, hb, ih hpre]

/-- Save a value, then load it from the front of any continuation. -/
structure Codec (α : Type) where
  save : α → List UInt8
  load : List UInt8 → Option (α × List UInt8)
  round : ∀ (a : α) (rest : List UInt8), load (save a ++ rest) = some (a, rest)

/-- Load a value that occupies the whole byte list. -/
def loadExact {α : Type} (c : Codec α) (bs : List UInt8) : Option α :=
  match c.load bs with
  | some (a, []) => some a
  | _ => none

theorem loadExact_save {α : Type} (c : Codec α) (a : α) :
    loadExact c (c.save a) = some a := by
  unfold loadExact
  rw [← List.append_nil (c.save a), c.round]

private theorem char_byte_round (c : Char) (h : c.toNat < 256) :
    Char.ofUInt8 (c.toUInt8) = c := by
  cases c with
  | mk v hv =>
    apply Char.ext
    simp [Char.ofUInt8, Char.toUInt8, Char.toNat] at *
    have hlt : v < (256 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt]
      simpa using h
    exact UInt32.mod_eq_of_lt hlt

private theorem digit_toNat_lt (c : Char) (h : c.isDigit = true) : c.toNat < 256 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hhi : c.val.toNat ≤ 57 := by
    have hle := (UInt32.le_iff_toNat_le).mp h.2
    have h9 : ('9'.val).toNat = 57 := by decide
    rwa [h9] at hle
  unfold Char.toNat
  omega

private theorem digit_byte_ne_zero (c : Char) (h : c.isDigit = true) : c.toUInt8 ≠ 0 := by
  have hlt := digit_toNat_lt c h
  have hlo : 48 ≤ c.toNat := by
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    have hle := (UInt32.le_iff_toNat_le).mp h.1
    have h48 : ('0'.val).toNat = 48 := by decide
    rw [h48, ← Char.toNat] at hle
    exact hle
  intro heq
  have hround := char_byte_round c hlt
  rw [heq] at hround
  have hzero : c.toNat = 0 := by
    unfold Char.toNat
    rw [show c.val = (Char.ofUInt8 0).val from congrArg (·.val) hround.symm]
    decide
  omega

private theorem map_eq_self {α : Type} (f : α → α) (l : List α) (h : ∀ a ∈ l, f a = a) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Decimal digits of `n`, then a zero byte. -/
def natBytes (n : Nat) : List UInt8 :=
  n.repr.toList.map Char.toUInt8

private theorem natBytes_ne_zero (n : Nat) : (0 : UInt8) ∉ natBytes n := by
  intro hmem
  rw [natBytes, Nat.toList_repr, List.mem_map] at hmem
  obtain ⟨c, hc, hb⟩ := hmem
  exact digit_byte_ne_zero c (Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc) hb

private theorem natBytes_chars (n : Nat) :
    String.ofList ((natBytes n).map Char.ofUInt8) = n.repr := by
  have hmap : (Nat.toDigits 10 n).map (Char.ofUInt8 ∘ Char.toUInt8) = Nat.toDigits 10 n := by
    apply map_eq_self
    intro c hc
    exact char_byte_round c
      (digit_toNat_lt c (Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc))
  rw [natBytes, List.map_map, Nat.toList_repr, hmap, ← Nat.toList_repr, String.ofList_toList]

private def natLoad (bs : List UInt8) : Option (Nat × List UInt8) :=
  match splitByte 0 bs with
  | none => none
  | some (digits, rest) =>
    match (String.ofList (digits.map Char.ofUInt8)).toNat? with
    | none => none
    | some n => some (n, rest)

private theorem nat_round (n : Nat) (rest : List UInt8) :
    natLoad (natBytes n ++ [0] ++ rest) = some (n, rest) := by
  have hsplit := splitByte_mark 0 (natBytes n) rest (natBytes_ne_zero n)
  have hlist : natBytes n ++ [0] ++ rest = natBytes n ++ (0 :: rest) := by simp
  simp [natLoad, hlist, hsplit, natBytes_chars, Nat.toNat?_repr]

/-- A natural number as decimal digits followed by a zero byte. -/
def natCodec : Codec Nat where
  save n := natBytes n ++ [0]
  load := natLoad
  round := nat_round

/-- `false` is the byte `0`. `true` is the byte `1`. -/
def boolCodec : Codec Bool where
  save
    | false => [0]
    | true => [1]
  load
    | 0 :: rest => some (false, rest)
    | 1 :: rest => some (true, rest)
    | _ => none
  round
    | false, _ => rfl
    | true, _ => rfl

private theorem ba_round (b : ByteArray) : b.data.toList.toByteArray = b := by
  cases b with
  | mk data =>
    cases data with
    | mk xs =>
      apply ByteArray.ext
      simp [List.data_toByteArray]

/-- UTF-8 bytes of `s`. -/
def utf8Bytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private theorem utf8Bytes_toByteArray (s : String) :
    (utf8Bytes s).toByteArray = s.toByteArray := by
  simpa [utf8Bytes] using ba_round s.toByteArray

theorem fromUTF8_toByteArray (s : String) :
    String.fromUTF8? s.toByteArray = some s := by
  have h : s.toByteArray.IsValidUTF8 := s.isValidUTF8
  simp [String.fromUTF8?, String.fromUTF8, h]

private def stringLoad (bs : List UInt8) : Option (String × List UInt8) :=
  match natCodec.load bs with
  | none => none
  | some (n, rest) =>
    if n ≤ rest.length then
      match String.fromUTF8? (rest.take n).toByteArray with
      | none => none
      | some s =>
        if utf8Bytes s = rest.take n then some (s, rest.drop n) else none
    else
      none

private theorem string_round (s : String) (rest : List UInt8) :
    stringLoad (natCodec.save (utf8Bytes s).length ++ utf8Bytes s ++ rest) = some (s, rest) := by
  unfold stringLoad
  rw [List.append_assoc, natCodec.round]
  simp [utf8Bytes_toByteArray, fromUTF8_toByteArray]

/-- A string as its UTF-8 length, then those bytes. -/
def stringCodec : Codec String where
  save s := natCodec.save (utf8Bytes s).length ++ utf8Bytes s
  load := stringLoad
  round := string_round

/-- `c` followed by `d`. -/
def pairCodec {α β : Type} (c : Codec α) (d : Codec β) : Codec (α × β) where
  save p := c.save p.1 ++ d.save p.2
  load bs :=
    match c.load bs with
    | none => none
    | some (a, rest) =>
      match d.load rest with
      | none => none
      | some (b, rest') => some ((a, b), rest')
  round p rest := by
    cases p with
    | mk a b =>
      simp [c.round, d.round]

/-- Read `n` values of `c`. -/
def loadCount {α : Type} (c : Codec α) : Nat → List UInt8 → Option (List α × List UInt8)
  | 0, rest => some ([], rest)
  | n + 1, bs =>
    match c.load bs with
    | none => none
    | some (a, rest) =>
      match loadCount c n rest with
      | none => none
      | some (as, rest') => some (a :: as, rest')

theorem loadCount_round {α : Type} (c : Codec α) (xs : List α) (rest : List UInt8) :
    loadCount c xs.length ((xs.map c.save).flatten ++ rest) = some (xs, rest) := by
  induction xs generalizing rest with
  | nil => simp [loadCount]
  | cons a xs ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc, loadCount]
    rw [c.round]
    simp [ih rest]

/-- A list as its length, then each element. -/
def listCodec {α : Type} (c : Codec α) : Codec (List α) where
  save xs := natCodec.save xs.length ++ (xs.map c.save).flatten
  load bs :=
    match natCodec.load bs with
    | none => none
    | some (n, rest) => loadCount c n rest
  round xs rest := by
    rw [List.append_assoc, natCodec.round]
    exact loadCount_round c xs rest

/-- Use `c` for the `α` underneath `β`. `f (g b) = b`. -/
def Codec.map {α β : Type} (c : Codec α) (f : α → β) (g : β → α)
    (h : ∀ b, f (g b) = b) : Codec β where
  save b := c.save (g b)
  load bs :=
    match c.load bs with
    | none => none
    | some (a, rest) => some (f a, rest)
  round b rest := by
    simp [c.round, h b]

private def optionSave {α : Type} (c : Codec α) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: c.save a

private def optionLoad {α : Type} (c : Codec α) :
    List UInt8 → Option (Option α × List UInt8)
  | 0 :: rest => some (none, rest)
  | 1 :: rest =>
    match c.load rest with
    | none => none
    | some (a, rest') => some (some a, rest')
  | _ => none

private theorem option_round {α : Type} (c : Codec α) (o : Option α) (rest : List UInt8) :
    optionLoad c (optionSave c o ++ rest) = some (o, rest) := by
  cases o with
  | none => rfl
  | some a => simp [optionSave, optionLoad, List.cons_append, c.round]

/-- `none` is the byte `0`. `some a` is the byte `1` followed by `a`. -/
def optionCodec {α : Type} (c : Codec α) : Codec (Option α) where
  save := optionSave c
  load := optionLoad c
  round := option_round c

#guard loadExact (optionCodec natCodec) ((optionCodec natCodec).save none) == some none
#guard loadExact (optionCodec natCodec) ((optionCodec natCodec).save (some 3)) == some (some 3)

end Web
