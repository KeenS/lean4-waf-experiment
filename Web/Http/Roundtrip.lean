/-
Round-trip for responses this codec builds.

`serializeResponse` writes the head and then the body bytes as stored. It does not
add `Content-Length` or chunked framing, so the inverse reads every byte after the
first blank line as the body.
-/

import Web.Http.Parse
import Web.Http.Serialize

namespace Web.Http

private theorem bounds_safe (c : Char) (lo hi : Nat)
    (hl : lo ≤ c.toNat) (hh : c.toNat ≤ hi) (hhi : hi ≤ 127) (hgt : 13 < lo)
    (hcolon : hi < 58 ∨ 58 < lo) :
    c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':' := by
  have hr : '\r'.toNat = 13 := by decide
  have hn : '\n'.toNat = 10 := by decide
  have hc : ':'.toNat = 58 := by decide
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro eq
    have : c.toNat = 13 := by rw [eq, hr]
    omega
  · intro eq
    have : c.toNat = 10 := by rw [eq, hn]
    omega
  · intro eq
    have : c.toNat = 58 := by rw [eq, hc]
    rcases hcolon with h | h <;> omega

private theorem isUpper_safe (c : Char) (h : c.isUpper = true) :
    c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':' := by
  simp only [Char.isUpper, ge_iff_le, decide_eq_true_eq, UInt32.le_iff_toNat_le, Char.toNat_val] at h
  have hA : 'A'.toNat = 65 := by decide
  have hZ : 'Z'.toNat = 90 := by decide
  have : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by simpa [hA, hZ, Char.toNat_val] using h
  exact bounds_safe c 65 90 this.1 this.2 (by decide) (by decide) (Or.inr (by decide))

private theorem isLower_safe (c : Char) (h : c.isLower = true) :
    c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':' := by
  simp only [Char.isLower, Bool.and_eq_true_iff, ge_iff_le, decide_eq_true_eq,
    UInt32.le_iff_toNat_le, Char.toNat_val] at h
  have ha : 'a'.toNat = 97 := by decide
  have hz : 'z'.toNat = 122 := by decide
  have : 97 ≤ c.toNat ∧ c.toNat ≤ 122 := by simpa [ha, hz, Char.toNat_val] using h
  exact bounds_safe c 97 122 this.1 this.2 (by decide) (by decide) (Or.inr (by decide))

private theorem isDigit_safe (c : Char) (h : c.isDigit = true) :
    c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':' := by
  simp only [Char.isDigit, Bool.and_eq_true_iff, ge_iff_le, decide_eq_true_eq,
    UInt32.le_iff_toNat_le, Char.toNat_val] at h
  have h0 : '0'.toNat = 48 := by decide
  have h9 : '9'.toNat = 57 := by decide
  have : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by simpa [h0, h9, Char.toNat_val] using h
  exact bounds_safe c 48 57 this.1 this.2 (by decide) (by decide) (Or.inl (by decide))

private theorem isAlpha_safe (c : Char) (h : c.isAlpha = true) :
    c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':' := by
  simp only [Char.isAlpha, Bool.or_eq_true_iff] at h
  rcases h with h | h
  · exact isUpper_safe c h
  · exact isLower_safe c h

/-- A token character is a single ASCII byte, and it is not CR, LF, or colon. -/
theorem isTChar_safe (c : Char) (h : isTChar c = true) :
    c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':' := by
  by_cases ha : c.isAlpha = true
  · exact isAlpha_safe c ha
  by_cases hd : c.isDigit = true
  · exact isDigit_safe c hd
  simp only [isTChar, ha, hd, Bool.false_or, Bool.or_eq_true_iff, decide_eq_true_eq] at h
  -- The mark disjunction is left-nested; peel one literal from the right at a time.
  have peel : ∀ {p : Prop} {x : Char},
      p ∨ c = x → (p → c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':') →
        x.toNat ≤ 127 ∧ x ≠ '\r' ∧ x ≠ '\n' ∧ x ≠ ':' →
          c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':' := by
    intro p x hor hp hx
    rcases hor with hp' | rfl
    · exact hp hp'
    · exact hx
  refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; refine peel h ?_ (by decide)
  intro h; subst h; decide

theorem isVChar_bounds (c : Char) (h : isVChar c = true) : 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E := by
  simpa [isVChar, Bool.and_eq_true_iff, decide_eq_true_eq] using h

theorem isReasonChar_safe (c : Char) (h : isReasonChar c = true) :
    c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  simp only [isReasonChar, Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  have hr : '\r'.toNat = 13 := by decide
  have hn : '\n'.toNat = 10 := by decide
  rcases h with (rfl | rfl) | ⟨h1, h2⟩
  · decide
  · decide
  · refine ⟨by omega, ?_, ?_⟩
    · intro eq
      have : c.toNat = 13 := by rw [eq, hr]
      omega
    · intro eq
      have : c.toNat = 10 := by rw [eq, hn]
      omega

theorem isFieldChar_safe (c : Char) (h : isFieldChar c = true) :
    c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  simp only [isFieldChar, Bool.or_eq_true_iff, decide_eq_true_eq] at h
  rcases h with (h | rfl) | rfl
  · have hb := isVChar_bounds c h
    have hr : '\r'.toNat = 13 := by decide
    have hn : '\n'.toNat = 10 := by decide
    refine ⟨by omega, ?_, ?_⟩
    · intro eq
      have : c.toNat = 13 := by rw [eq, hr]
      omega
    · intro eq
      have : c.toNat = 10 := by rw [eq, hn]
      omega
  · decide
  · decide

private theorem name_safe (n : HeaderName) : ∀ c ∈ n.value.toList, c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ ':' := by
  intro c hc
  have ht := (tokenOk_spec n.value n.ok).2 c hc
  have hs := isTChar_safe c ht
  exact ⟨hs.1, hs.2.1, hs.2.2.2⟩

private theorem value_safe (v : FieldValue) : ∀ c ∈ v.value.toList, c.toNat ≤ 127 ∧ c ≠ '\r' := by
  intro c hc
  have hall := (by
    have h := v.ok
    simp only [fieldOk, Bool.and_eq_true_iff, List.all_eq_true] at h
    exact h.1.1 c hc)
  exact ⟨(isFieldChar_safe c hall).1, (isFieldChar_safe c hall).2.1⟩

private theorem phrase_safe (s : Status) : ∀ c ∈ s.phrase.toList, c.toNat ≤ 127 ∧ c ≠ '\r' := by
  intro c hc
  have hr := phraseOk_spec s.phrase s.phrase_ok c hc
  exact ⟨(isReasonChar_safe c hr).1, (isReasonChar_safe c hr).2.1⟩

private theorem code_safe (s : Status) : ∀ c ∈ s.codeText.toList, c.toNat ≤ 127 ∧ c ≠ '\r' := by
  intro c hc
  have hs := Status.codeText_safe s c hc
  exact ⟨hs.1, hs.2.1⟩

private theorem versionChars : version.toList = ['H', 'T', 'T', 'P', '/', '1', '.', '1'] := by
  native_decide

private theorem spChars : (" ").toList = [' '] := by native_decide

private theorem sepChars : (": ").toList = [':', ' '] := by native_decide

private theorem crlfStr : ("\r\n").toList = ['\r', '\n'] := by native_decide

private theorem blankStr : ("\r\n\r\n").toList = ['\r', '\n', '\r', '\n'] := by native_decide

private theorem prefix_safe :
    ∀ c ∈ ['H', 'T', 'T', 'P', '/', '1', '.', '1', ' '], c.toNat ≤ 127 ∧ c ≠ '\r' := by
  decide

private theorem headPrefix_safe :
    ∀ c ∈ (version ++ " ").toList, c.toNat ≤ 127 ∧ c ≠ '\r' := by
  simp [String.toList_append, versionChars, spChars]

private theorem statusLine_safe (s : Status) :
    ∀ c ∈ (version ++ " " ++ s.toString).toList, c.toNat ≤ 127 ∧ c ≠ '\r' := by
  intro c hc
  have hlist : (version ++ " " ++ s.toString).toList =
      (version ++ " ").toList ++ (s.codeText.toList ++ ((" ").toList ++ s.phrase.toList)) := by
    simp [Status.toString, String.toList_append, List.append_assoc]
  rw [hlist] at hc
  obtain hc | hc := List.mem_append.mp hc
  · exact headPrefix_safe c hc
  obtain hc | hc := List.mem_append.mp hc
  · exact code_safe s c hc
  obtain hc | hc := List.mem_append.mp hc
  · simp [spChars] at hc
    subst hc
    decide
  · exact phrase_safe s c hc

private theorem fieldLine_safe (f : Field) :
    ∀ c ∈ (fieldLine f).toList, c.toNat ≤ 127 ∧ c ≠ '\r' := by
  intro c hc
  have hmem : c ∈ f.name.value.toList ∨ c = ':' ∨ c = ' ' ∨ c ∈ f.value.value.toList := by
    simpa [fieldLine, String.toList_append, sepChars, List.mem_append, List.mem_cons,
      List.mem_nil_iff, or_false, List.append_assoc] using hc
  rcases hmem with hc | rfl | rfl | hc
  · exact ⟨(name_safe f.name c hc).1, (name_safe f.name c hc).2.1⟩
  · decide
  · decide
  · exact value_safe f.value c hc

private theorem name_ne_colon (n : HeaderName) : ∀ c ∈ n.value.toList, (c != ':') = true := by
  intro c hc
  exact bne_iff_ne.mpr (name_safe n c hc).2.2

private theorem statusLine_ne (s : Status) : (version ++ " " ++ s.toString).toList ≠ [] := by
  simp [String.toList_append, versionChars]

private theorem fieldLine_ne (f : Field) : (fieldLine f).toList ≠ [] := by
  have hnot : f.name.value.isEmpty = false := by
    have h := (tokenOk_spec f.name.value f.name.ok).1
    rwa [Bool.not_eq_true'] at h
  have hne : f.name.value ≠ "" := String.isEmpty_eq_false_iff.mp hnot
  intro hnil
  apply hne
  simp [fieldLine, String.toList_append, sepChars, List.append_eq_nil_iff] at hnil

/-- SP or HTAB. -/
def isWsp (c : Char) : Bool :=
  c == ' ' || c == '\t'

private theorem isWsp_space : isWsp ' ' = true := by decide

private theorem isVChar_not_wsp {c : Char} (h : isVChar c = true) : ¬ isWsp c := by
  have hb := isVChar_bounds c h
  have hs : ' '.toNat = 32 := by decide
  have ht : '\t'.toNat = 9 := by decide
  intro hw
  simp only [isWsp, Bool.or_eq_true_iff, beq_iff_eq] at hw
  rcases hw with rfl | rfl
  · simp [hs] at hb
  · simp [ht] at hb

private theorem field_ends (v : FieldValue) :
    ∀ c, v.value.toList.head? = some c → isVChar c = true := by
  intro c hc
  have h := v.ok
  simp only [fieldOk, Bool.and_eq_true_iff] at h
  simp only [hc] at h
  simpa using h.1.2

private theorem field_last (v : FieldValue) :
    ∀ c, v.value.toList.getLast? = some c → isVChar c = true := by
  intro c hc
  have h := v.ok
  simp only [fieldOk, Bool.and_eq_true_iff] at h
  simp only [hc] at h
  simpa using h.2

/-- Drop leading and trailing SP / HTAB. -/
def trimOws (cs : List Char) : List Char :=
  ((cs.dropWhile isWsp).reverse.dropWhile isWsp).reverse

theorem trimOws_field (v : FieldValue) : trimOws (' ' :: v.value.toList) = v.value.toList := by
  cases hcs : v.value.toList with
  | nil =>
    simp [trimOws, isWsp_space, List.dropWhile_cons_of_pos, List.dropWhile_nil]
  | cons c cs =>
    have hhead : isVChar c = true := field_ends v c (by simp [hcs])
    have hlast? : ∃ d, (c :: cs).getLast? = some d ∧ isVChar d = true := by
      have hs : (c :: cs).getLast?.isSome := by simp
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨d, hd, field_last v d (hcs ▸ hd)⟩
    obtain ⟨d, hd, hvd⟩ := hlast?
    have hnotc : ¬ isWsp c := isVChar_not_wsp hhead
    have hnotd : ¬ isWsp d := isVChar_not_wsp hvd
    have hdrop : (' ' :: c :: cs).dropWhile isWsp = c :: cs := by
      rw [List.dropWhile_cons_of_pos isWsp_space, List.dropWhile_cons_of_neg hnotc]
    unfold trimOws
    rw [hdrop]
    obtain ⟨pref, hp⟩ := List.getLast?_eq_some_iff.mp hd
    rw [hp, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.dropWhile_cons_of_neg hnotd, List.reverse_cons, List.reverse_reverse]

private theorem toUInt8_toNat_of_ascii (c : Char) (h : c.toNat ≤ 127) : c.toUInt8.toNat = c.toNat := by
  have hlt : c.toNat < 256 := by omega
  have h8 : c.val.toNat < 2 ^ 8 := by simpa [Char.toNat_val] using hlt
  rw [Char.toUInt8, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt h8, Char.toNat_val]

private theorem utf8EncodeChar_ascii (c : Char) (h : c.toNat ≤ 127) :
    String.utf8EncodeChar c = [c.toUInt8] := by
  apply String.utf8EncodeChar_eq_singleton
  rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
  have h127 : ((127 : UInt32).toNat) = 127 := UInt32.toNat_ofNat_of_lt (by decide)
  simpa [Char.toNat_val, h127] using h

private theorem flatMap_utf8_ascii (cs : List Char) (h : ∀ c ∈ cs, c.toNat ≤ 127) :
    cs.flatMap String.utf8EncodeChar = cs.map (·.toUInt8) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp [utf8EncodeChar_ascii c (h c (by simp)), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem toByteArray_ascii (s : String) (h : ∀ c ∈ s.toList, c.toNat ≤ 127) :
    s.toByteArray.data.toList = s.toList.map (·.toUInt8) := by
  rw [← String.utf8Encode_toList]
  unfold List.utf8Encode
  rw [List.toList_data_toByteArray, flatMap_utf8_ascii _ h]

private theorem bytesOfData (b : ByteArray) : b.data.toList.toByteArray = b := by
  apply ByteArray.ext
  simp [List.data_toByteArray]

private theorem crByte : '\r'.toUInt8 = 13 := by decide

private theorem lfByte : '\n'.toUInt8 = 10 := by decide

/-- `true` when the list begins with CRLF CRLF. -/
def isBlankAt : List UInt8 → Bool
  | [] => false
  | b1 :: rest =>
    if b1 == 13 then
      match rest with
      | [] => false
      | b2 :: rest2 =>
        if b2 == 10 then
          match rest2 with
          | [] => false
          | b3 :: rest3 =>
            if b3 == 13 then
              match rest3 with
              | [] => false
              | b4 :: _ => b4 == 10
            else
              false
        else
          false
    else
      false

private theorem isBlankAt_ne {b : UInt8} (bs : List UInt8) (h : b ≠ 13) :
    isBlankAt (b :: bs) = false := by
  have hb : (b == 13) = false := beq_eq_false_iff_ne.mpr h
  simp [isBlankAt, hb]

private theorem isBlankAt_yes (rest : List UInt8) :
    isBlankAt (13 :: 10 :: 13 :: 10 :: rest) = true := by
  simp [isBlankAt]

private theorem isBlankAt_crlf_ne {b : UInt8} (bs : List UInt8) (h : b ≠ 13) :
    isBlankAt (13 :: 10 :: b :: bs) = false := by
  have hb : (b == 13) = false := beq_eq_false_iff_ne.mpr h
  simp [isBlankAt, hb]

/-- Bytes before the first CRLF CRLF, and the bytes after it. -/
def splitHead (acc : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: bs =>
    if isBlankAt (b :: bs) then
      some (acc.reverse, bs.drop 3)
    else
      splitHead (b :: acc) bs

private theorem splitHead_cons (acc : List UInt8) (b : UInt8) (bs : List UInt8) :
    splitHead acc (b :: bs) =
      (if isBlankAt (b :: bs) then some (acc.reverse, bs.drop 3) else splitHead (b :: acc) bs) :=
  rfl

private theorem splitHead_step {acc : List UInt8} {b : UInt8} {bs : List UInt8}
    (h : isBlankAt (b :: bs) = false) :
    splitHead acc (b :: bs) = splitHead (b :: acc) bs := by
  rw [splitHead_cons, h]
  exact ite_eq_right (by decide : ¬ (false = true))

private theorem splitHead_ne {acc : List UInt8} {b : UInt8} {bs : List UInt8} (h : b ≠ 13) :
    splitHead acc (b :: bs) = splitHead (b :: acc) bs :=
  splitHead_step (isBlankAt_ne bs h)

private theorem splitHead_skip {acc p rest : List UInt8} (h : ∀ b ∈ p, b ≠ 13) :
    splitHead acc (p ++ rest) = splitHead (p.reverse ++ acc) rest := by
  induction p generalizing acc with
  | nil => simp
  | cons b bs ih =>
    rw [List.cons_append, splitHead_ne (h b (by simp))]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem drop_blank_tail (rest : List UInt8) :
    (10 :: 13 :: 10 :: rest).drop 3 = rest := by
  simp [List.drop_succ_cons, List.drop_zero]

private theorem splitHead_blank (acc rest : List UInt8) :
    splitHead acc (13 :: 10 :: 13 :: 10 :: rest) = some (acc.reverse, rest) := by
  rw [splitHead_cons, isBlankAt_yes, ite_eq_left (by decide : (true = true)), drop_blank_tail]

private theorem splitHead_crlf_ne (acc : List UInt8) {b : UInt8} {bs : List UInt8} (h : b ≠ 13) :
    splitHead acc (13 :: 10 :: b :: bs) = splitHead (b :: 10 :: 13 :: acc) bs := by
  have h10 : (10 : UInt8) ≠ 13 := by decide
  rw [splitHead_step (isBlankAt_crlf_ne bs h)]
  rw [splitHead_ne h10]
  rw [splitHead_ne h]

/-- Lines joined by a single CRLF. No break after the last line. -/
def joinBytes : List (List UInt8) → List UInt8
  | [] => []
  | [l] => l
  | l :: t :: ts => l ++ [13, 10] ++ joinBytes (t :: ts)

private theorem splitHead_lines (acc : List UInt8) (lines : List (List UInt8)) (rest : List UInt8)
    (hno : ∀ l ∈ lines, ∀ b ∈ l, b ≠ 13) (hne : ∀ l ∈ lines, l ≠ []) (hl : lines ≠ []) :
    splitHead acc (joinBytes lines ++ (13 :: 10 :: 13 :: 10 :: rest)) =
      some (acc.reverse ++ joinBytes lines, rest) := by
  induction lines generalizing acc with
  | nil => exact absurd rfl hl
  | cons l ls ih =>
    cases ls with
    | nil =>
      have hskip := splitHead_skip (acc := acc) (p := l) (rest := 13 :: 10 :: 13 :: 10 :: rest)
        (hno l (by simp))
      simp only [joinBytes] at hskip ⊢
      rw [hskip, splitHead_blank]
      simp [List.reverse_append, List.reverse_reverse]
    | cons m ms =>
      have hnol : ∀ b ∈ l, b ≠ 13 := hno l (by simp)
      have htail_no : ∀ line ∈ m :: ms, ∀ b ∈ line, b ≠ 13 :=
        fun line hmem b hb => hno line (List.mem_cons_of_mem _ hmem) b hb
      have htail_ne : ∀ line ∈ m :: ms, line ≠ [] :=
        fun line hmem => hne line (List.mem_cons_of_mem _ hmem)
      have hmne : m ≠ [] := hne m (List.mem_cons_of_mem _ (by simp))
      have hjoin : joinBytes (l :: m :: ms) = l ++ (13 :: 10 :: joinBytes (m :: ms)) := by
        simp [joinBytes, List.append_assoc]
      rw [hjoin]
      have hskip := splitHead_skip (acc := acc) (p := l)
        (rest := 13 :: 10 :: (joinBytes (m :: ms) ++ (13 :: 10 :: 13 :: 10 :: rest))) hnol
      have hlist :
          l ++ (13 :: 10 :: joinBytes (m :: ms)) ++ (13 :: 10 :: 13 :: 10 :: rest) =
            l ++ (13 :: 10 :: (joinBytes (m :: ms) ++ (13 :: 10 :: 13 :: 10 :: rest))) := by
        simp [List.append_assoc]
      rw [hlist, hskip]
      obtain ⟨b, bs, hbjoin, hbmem⟩ : ∃ b bs, joinBytes (m :: ms) = b :: bs ∧ b ∈ m := by
        cases hm : m with
        | nil => exact absurd hm hmne
        | cons b bs =>
          cases ms with
          | nil =>
            exact ⟨b, bs, by simp [joinBytes], by simp⟩
          | cons m2 ms2 =>
            exact ⟨b, bs ++ ([13, 10] ++ joinBytes (m2 :: ms2)), by simp [joinBytes], by simp⟩
      have hb : b ≠ 13 := htail_no m (by simp) b hbmem
      rw [hbjoin]
      have hcons :
          13 :: 10 :: ((b :: bs) ++ (13 :: 10 :: 13 :: 10 :: rest)) =
            13 :: 10 :: b :: (bs ++ (13 :: 10 :: 13 :: 10 :: rest)) := by
        simp
      rw [hcons, splitHead_crlf_ne _ hb]
      have ih' := ih (acc := 10 :: 13 :: (l.reverse ++ acc)) htail_no htail_ne (by simp)
      rw [hbjoin] at ih'
      have hstep :
          splitHead (10 :: 13 :: (l.reverse ++ acc))
              ((b :: bs) ++ (13 :: 10 :: 13 :: 10 :: rest)) =
            splitHead (b :: 10 :: 13 :: (l.reverse ++ acc))
              (bs ++ (13 :: 10 :: 13 :: 10 :: rest)) := by
        simp [splitHead_ne hb]
      rw [hstep] at ih'
      rw [ih']
      simp [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- Lines split on CRLF. A buffer with no break is one line. -/
def readLines (acc : List Char) : List Char → List (List Char)
  | [] => [acc.reverse]
  | c :: cs =>
    if c = '\r' then
      match cs with
      | [] => [(c :: acc).reverse]
      | d :: ds =>
        if d = '\n' then
          acc.reverse :: readLines [] ds
        else
          readLines (d :: c :: acc) ds
    else
      readLines (c :: acc) cs

private theorem readLines_ne {acc : List Char} {c : Char} {cs : List Char} (h : c ≠ '\r') :
    readLines acc (c :: cs) = readLines (c :: acc) cs := by
  cases cs with
  | nil =>
    rw [readLines.eq_2]
    exact ite_eq_right h
  | cons d ds =>
    rw [readLines.eq_3]
    exact ite_eq_right h

private theorem readLines_skip {acc line rest : List Char} (h : ∀ c ∈ line, c ≠ '\r') :
    readLines acc (line ++ rest) = readLines (line.reverse ++ acc) rest := by
  induction line generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.cons_append, readLines_ne (h c (by simp))]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem readLines_crlf (acc rest : List Char) :
    readLines acc ('\r' :: '\n' :: rest) = acc.reverse :: readLines [] rest := by
  rw [readLines.eq_3, ite_eq_left (Eq.refl '\r'), ite_eq_left (Eq.refl '\n')]

/-- Characters joined by CRLF. No break after the last line. -/
def joinChars : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: t :: ts => l ++ ['\r', '\n'] ++ joinChars (t :: ts)

private theorem readLines_join {lines : List (List Char)}
    (hno : ∀ l ∈ lines, ∀ c ∈ l, c ≠ '\r') (hl : lines ≠ []) :
    readLines [] (joinChars lines) = lines := by
  induction lines with
  | nil => exact absurd rfl hl
  | cons l ls ih =>
    cases ls with
    | nil =>
      have hskip := readLines_skip (acc := []) (line := l) (rest := []) (hno l (by simp))
      simp only [List.append_nil, joinChars] at hskip ⊢
      rw [hskip]
      simp [readLines]
    | cons m ms =>
      have hskip := readLines_skip (acc := []) (line := l)
        (rest := ['\r', '\n'] ++ joinChars (m :: ms)) (hno l (by simp))
      have hjoin : joinChars (l :: m :: ms) = l ++ (['\r', '\n'] ++ joinChars (m :: ms)) := by
        simp [joinChars]
      rw [hjoin, hskip]
      have hcr : ['\r', '\n'] ++ joinChars (m :: ms) = '\r' :: '\n' :: joinChars (m :: ms) := by
        simp
      rw [hcr, readLines_crlf]
      have ih' := ih (fun line hmem => hno line (List.mem_cons_of_mem _ hmem)) (by simp)
      simp [ih']

/-- Decode one ASCII byte. A byte at or above 128 is `none`. -/
def bytesToChars : List UInt8 → Option (List Char)
  | [] => some []
  | b :: bs =>
    if decide (b.toNat < 128) then
      (bytesToChars bs).map (fun cs => Char.ofNat b.toNat :: cs)
    else
      none

private theorem bytesToChars_ascii (cs : List Char) (h : ∀ c ∈ cs, c.toNat ≤ 127) :
    bytesToChars (cs.map (·.toUInt8)) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.toNat ≤ 127 := h c (by simp)
    have hnat := toUInt8_toNat_of_ascii c hc
    have hlt : c.toUInt8.toNat < 128 := by omega
    have hdec : decide (c.toUInt8.toNat < 128) = true := decide_eq_true hlt
    simp only [List.map_cons, bytesToChars, hdec, ite_true]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [hnat, Char.ofNat_toNat]

private theorem toList_joinLines (ls : List String) :
    (joinLines ls).toList = joinChars (ls.map (·.toList)) := by
  induction ls with
  | nil => simp [joinLines, joinChars]
  | cons s ls ih =>
    cases ls with
    | nil => simp [joinLines, joinChars]
    | cons t ts =>
      simp [joinLines, joinChars, String.toList_append, ih, crlfStr]

/-- Status line, then one character list per header field. -/
def charLines (r : Response) : List (List Char) :=
  (headLines r).map (·.toList)

private theorem charLines_eq (r : Response) :
    charLines r =
      (version ++ " " ++ r.status.toString).toList ::
        r.headers.map (fun f => (fieldLine f).toList) := by
  simp [charLines, headLines]

private theorem charLines_noCr (r : Response) : ∀ l ∈ charLines r, ∀ c ∈ l, c ≠ '\r' := by
  rw [charLines_eq]
  intro l hl c hc
  simp only [List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨f, _, rfl⟩
  · exact (statusLine_safe r.status c hc).2
  · exact (fieldLine_safe f c hc).2

private theorem charLines_ascii (r : Response) : ∀ l ∈ charLines r, ∀ c ∈ l, c.toNat ≤ 127 := by
  rw [charLines_eq]
  intro l hl c hc
  simp only [List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨f, _, rfl⟩
  · exact (statusLine_safe r.status c hc).1
  · exact (fieldLine_safe f c hc).1

private theorem charLines_ne (r : Response) : ∀ l ∈ charLines r, l ≠ [] := by
  rw [charLines_eq]
  intro l hl
  simp only [List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨f, _, rfl⟩
  · exact statusLine_ne r.status
  · exact fieldLine_ne f

private theorem joinChars_ascii (lines : List (List Char))
    (h : ∀ l ∈ lines, ∀ c ∈ l, c.toNat ≤ 127) :
    ∀ c ∈ joinChars lines, c.toNat ≤ 127 := by
  induction lines with
  | nil => simp [joinChars]
  | cons l ls ih =>
    cases ls with
    | nil =>
      simpa [joinChars] using h l (by simp)
    | cons m ms =>
      intro c hc
      have hmem : c ∈ l ∨ c = '\r' ∨ c = '\n' ∨ c ∈ joinChars (m :: ms) := by
        simpa [joinChars, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] using hc
      rcases hmem with hc | rfl | rfl | hc
      · exact h l (by simp) c hc
      · decide
      · decide
      · exact ih (fun line hmem => h line (List.mem_cons_of_mem _ hmem)) c hc

private theorem responseHead_toList (r : Response) :
    (responseHead r).toList = joinChars (charLines r) ++ ['\r', '\n', '\r', '\n'] := by
  simp [responseHead, charLines, toList_joinLines, String.toList_append, blankStr]

private theorem responseHead_ascii (r : Response) :
    ∀ c ∈ (responseHead r).toList, c.toNat ≤ 127 := by
  rw [responseHead_toList]
  intro c hc
  have hmem : c ∈ joinChars (charLines r) ∨ c = '\r' ∨ c = '\n' ∨ c = '\r' ∨ c = '\n' := by
    simpa [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] using hc
  rcases hmem with hc | rfl | rfl | rfl | rfl
  · exact joinChars_ascii _ (charLines_ascii r) c hc
  · decide
  · decide
  · decide
  · decide

private theorem map_crlf4 :
    (['\r', '\n', '\r', '\n'] : List Char).map (·.toUInt8) = [13, 10, 13, 10] := by
  simp [crByte, lfByte]

private theorem map_joinChars (lines : List (List Char)) :
    (joinChars lines).map (·.toUInt8) = joinBytes (lines.map (List.map (·.toUInt8))) := by
  induction lines with
  | nil => simp [joinChars, joinBytes]
  | cons l ls ih =>
    cases ls with
    | nil => simp [joinChars, joinBytes]
    | cons m ms =>
      simp [joinChars, joinBytes, List.map_append, ih, crByte, lfByte]

/-- Header lines as the ASCII bytes `serializeResponse` writes. -/
def byteLines (r : Response) : List (List UInt8) :=
  (charLines r).map (List.map (·.toUInt8))

private theorem byteLines_no13 (r : Response) : ∀ l ∈ byteLines r, ∀ b ∈ l, b ≠ 13 := by
  intro l hl b hb
  rw [byteLines, List.mem_map] at hl
  obtain ⟨cl, hcl, rfl⟩ := hl
  rw [List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  intro hb13
  have hnat := toUInt8_toNat_of_ascii c (charLines_ascii r cl hcl c hc)
  have hr : '\r'.toNat = 13 := by decide
  have h13 : ((13 : UInt8).toNat) = 13 := UInt8.toNat_ofNat_of_lt (by decide)
  have : c.toNat = '\r'.toNat := by rw [← hnat, hb13, h13, hr]
  exact charLines_noCr r cl hcl c hc (Char.toNat_inj.mp this)

private theorem byteLines_ne (r : Response) : ∀ l ∈ byteLines r, l ≠ [] := by
  intro l hl
  rw [byteLines, List.mem_map] at hl
  obtain ⟨cl, hcl, rfl⟩ := hl
  simpa [List.map_eq_nil_iff] using charLines_ne r cl hcl

private theorem responseHead_bytes (r : Response) :
    (responseHead r).toByteArray.data.toList =
      joinBytes (byteLines r) ++ [13, 10, 13, 10] := by
  rw [toByteArray_ascii _ (responseHead_ascii r), responseHead_toList, List.map_append,
    map_joinChars, map_crlf4]
  rfl

private theorem serialize_list (r : Response) :
    (serializeResponse r).data.toList =
      joinBytes (byteLines r) ++ (13 :: 10 :: 13 :: 10 :: r.body.data.toList) := by
  simp [serializeResponse, responseHead_bytes, List.append_assoc]

private theorem split_serialize (r : Response) :
    splitHead [] (serializeResponse r).data.toList =
      some (joinBytes (byteLines r), r.body.data.toList) := by
  rw [serialize_list]
  exact splitHead_lines [] (byteLines r) r.body.data.toList (byteLines_no13 r) (byteLines_ne r)
    (by simp [byteLines, charLines_eq])

private theorem chars_of_head (r : Response) :
    bytesToChars (joinBytes (byteLines r)) = some (joinChars (charLines r)) := by
  have hascii : ∀ c ∈ joinChars (charLines r), c.toNat ≤ 127 :=
    joinChars_ascii _ (charLines_ascii r)
  rw [byteLines, ← map_joinChars]
  exact bytesToChars_ascii _ hascii

private theorem lines_of_head (r : Response) :
    readLines [] (joinChars (charLines r)) = charLines r :=
  readLines_join (charLines_noCr r) (by simp [charLines_eq])

def httpPrefix : List Char := ['H', 'T', 'T', 'P', '/', '1', '.', '1', ' ']

/-- Drop `p` from the front, or `none` when `p` is not a prefix. -/
def dropPrefix : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _, [] => none
  | p :: ps, c :: cs => if p = c then dropPrefix ps cs else none

private theorem dropPrefix_append (p rest : List Char) : dropPrefix p (p ++ rest) = some rest := by
  induction p generalizing rest with
  | nil => simp [dropPrefix]
  | cons a as ih =>
    unfold dropPrefix
    simp [ih]

private theorem status_toList (s : Status) :
    ∃ c1 c2 c3,
      (version ++ " " ++ s.toString).toList =
        httpPrefix ++ (c1 :: c2 :: c3 :: ' ' :: s.phrase.toList) ∧
      Status.decodeDigit c1 = some (s.code / 100) ∧
      Status.decodeDigit c2 = some ((s.code / 10) % 10) ∧
      Status.decodeDigit c3 = some (s.code % 10) ∧
      s.code = 100 * (s.code / 100) + 10 * ((s.code / 10) % 10) + s.code % 10 := by
  obtain ⟨c1, c2, c3, hl, d1, d2, d3, hc⟩ := Status.decode_codeText s
  refine ⟨c1, c2, c3, ?_, d1, d2, d3, hc⟩
  simp [Status.toString, String.toList_append, versionChars, spChars, hl, httpPrefix]

/-- One header field line, `name ":" value` with optional surrounding whitespace. -/
def parseFieldChars (cs : List Char) : Except String Field :=
  match cs.dropWhile (· != ':') with
  | [] => .error "header missing colon"
  | c :: value =>
    if c = ':' then
      match HeaderName.of? (String.ofList (cs.takeWhile (· != ':'))),
          FieldValue.of? (String.ofList (trimOws value)) with
      | some n, some v => .ok { name := n, value := v }
      | none, _ => .error "bad header name"
      | _, none => .error "bad header value"
    else
      .error "header missing colon"

private theorem fieldChars (f : Field) :
    (fieldLine f).toList = f.name.value.toList ++ (':' :: (' ' :: f.value.value.toList)) := by
  simp [fieldLine, String.toList_append, sepChars, List.append_assoc]

private theorem parseFieldChars_ok (f : Field) : parseFieldChars (fieldLine f).toList = .ok f := by
  have hname := name_ne_colon f.name
  have htake :
      ((fieldLine f).toList).takeWhile (· != ':') = f.name.value.toList := by
    rw [fieldChars, List.takeWhile_append_of_pos hname]
    simp
  have hdrop :
      ((fieldLine f).toList).dropWhile (· != ':') = ':' :: (' ' :: f.value.value.toList) := by
    rw [fieldChars, List.dropWhile_append_of_pos hname]
    simp
  unfold parseFieldChars
  rw [hdrop]
  simp [htake, trimOws_field, String.ofList_toList, HeaderName.of?_self, FieldValue.of?_self]

/-- Header field lines, in order. -/
def parseFieldList : List (List Char) → Except String (List Field)
  | [] => .ok []
  | l :: ls =>
    match parseFieldChars l, parseFieldList ls with
    | .ok f, .ok fs => .ok (f :: fs)
    | .error e, _ => .error e
    | _, .error e => .error e

private theorem parseFieldList_ok (fs : List Field) :
    parseFieldList (fs.map fun f => (fieldLine f).toList) = .ok fs := by
  induction fs with
  | nil => simp [parseFieldList]
  | cons f fs ih =>
    unfold parseFieldList
    simp [parseFieldChars_ok, ih]

private def parseCodeTail (c1 c2 c3 : Char) (phrase : List Char) : Except String Status :=
  match Status.decodeDigit c1, Status.decodeDigit c2, Status.decodeDigit c3 with
  | some a, some b, some d =>
    match Status.of? (100 * a + 10 * b + d) (String.ofList phrase) with
    | some st => .ok st
    | none => .error "bad status"
  | _, _, _ => .error "bad status"

/-- The characters after `HTTP/1.1 SP`. -/
def parseAfterPrefix : List Char → Except String Status
  | c1 :: c2 :: c3 :: sp :: phrase =>
    if sp = ' ' then parseCodeTail c1 c2 c3 phrase else .error "bad status line"
  | _ => .error "bad status line"

/-- Status line `HTTP/1.1 SP code SP reason-phrase`. -/
def parseStatusChars (cs : List Char) : Except String Status :=
  match dropPrefix httpPrefix cs with
  | none => .error "bad status line"
  | some rest => parseAfterPrefix rest

private theorem parseStatusChars_ok (s : Status) :
    parseStatusChars (version ++ " " ++ s.toString).toList = .ok s := by
  obtain ⟨c1, c2, c3, hlist, d1, d2, d3, hc⟩ := status_toList s
  unfold parseStatusChars
  rw [hlist, dropPrefix_append]
  simp [parseAfterPrefix, parseCodeTail, d1, d2, d3, ← hc, String.ofList_toList, Status.of?_self]

/-- Parse the lines of a header block and attach an unframed body. -/
def parseLineList : List (List Char) → List UInt8 → ParseResult Response
  | [] => fun _ => .error "bad status line"
  | status :: fields => fun body =>
    match parseStatusChars status, parseFieldList fields with
    | .ok st, .ok hs => .done { status := st, headers := hs, body := body.toByteArray }
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Head characters plus a body that is already unframed. -/
def parseChars (cs : List Char) (body : List UInt8) : ParseResult Response :=
  parseLineList (readLines [] cs) body

private theorem parseChars_resp (r : Response) :
    parseChars (joinChars (charLines r)) r.body.data.toList = .done r := by
  rw [parseChars, lines_of_head, charLines_eq, parseLineList.eq_2,
    parseStatusChars_ok, parseFieldList_ok]
  simp [bytesOfData]

/-- One split of a response buffer. No blank line yet is `needMore`. -/
def finishParse : Option (List UInt8 × List UInt8) → ParseResult Response
  | none => .needMore
  | some (head, body) =>
    match bytesToChars head with
    | none => .error "non-ASCII in message head"
    | some cs => parseChars cs body

/-- Split the head at the first blank line. Missing that line is `needMore`. -/
def parseList (bs : List UInt8) : ParseResult Response :=
  finishParse (splitHead [] bs)

/-- Parse one response written by `serializeResponse`. -/
def parseResponse (bytes : ByteArray) : ParseResult Response :=
  parseList bytes.data.toList

private theorem finishParse_chars (head body : List UInt8) (cs : List Char)
    (h : bytesToChars head = some cs) :
    finishParse (some (head, body)) = parseChars cs body := by
  unfold finishParse
  simp [h]

/-- Every response this codec serializes parses back to itself. -/
theorem parse_serialize (resp : Response) :
    parseResponse (serializeResponse resp) = .done resp := by
  rw [parseResponse, parseList, split_serialize,
    finishParse_chars _ _ _ (chars_of_head resp), parseChars_resp]

private def fld (name value : String) : Field :=
  match HeaderName.of? name, FieldValue.of? value with
  | some n, some v => { name := n, value := v }
  | _, _ => { name := HeaderName.host, value := FieldValue.empty }

private def noContent : Status :=
  match Status.of? 204 "" with
  | some s => s
  | none => Status.ok

#guard parseResponse (serializeResponse (Response.ok "hi".toByteArray)) ==
  .done (Response.ok "hi".toByteArray)
#guard parseResponse (serializeResponse {
    status := Status.notFound
    headers := [fld "Content-Type" "text/html; charset=utf-8"]
    body := "no".toByteArray
  }) == .done {
    status := Status.notFound
    headers := [fld "Content-Type" "text/html; charset=utf-8"]
    body := "no".toByteArray
  }
#guard parseResponse (serializeResponse (Response.ok ⟨#[0, 255]⟩)) ==
  .done (Response.ok ⟨#[0, 255]⟩)
#guard parseResponse (serializeResponse {
    status := noContent
    headers := []
    body := ByteArray.empty
  }) == .done {
    status := noContent
    headers := []
    body := ByteArray.empty
  }

end Web.Http
