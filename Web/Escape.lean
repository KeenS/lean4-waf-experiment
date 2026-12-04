/-
Escape user text before it is concatenated into HTML.
`<` and `>` do not occur in the output. `&` occurs only as the first
character of `&lt;`, `&gt;`, or `&amp;` (and, for attributes, `&quot;` or `&#39;`).
-/

namespace Web

/-- Text in which `<`, `>`, and `&` occur only inside the entities `escapeText` emits. -/
inductive SafeText : List Char → Prop where
  | nil : SafeText []
  | char {c cs} : c ≠ '<' → c ≠ '>' → c ≠ '&' → SafeText cs → SafeText (c :: cs)
  | lt {cs} : SafeText cs → SafeText ('&' :: 'l' :: 't' :: ';' :: cs)
  | gt {cs} : SafeText cs → SafeText ('&' :: 'g' :: 't' :: ';' :: cs)
  | amp {cs} : SafeText cs → SafeText ('&' :: 'a' :: 'm' :: 'p' :: ';' :: cs)

/-- An attribute value safe to place in either single or double quotes. -/
inductive SafeAttr : List Char → Prop where
  | nil : SafeAttr []
  | char {c cs} :
      c ≠ '<' → c ≠ '>' → c ≠ '&' → c ≠ '"' → c ≠ '\'' →
      SafeAttr cs → SafeAttr (c :: cs)
  | lt {cs} : SafeAttr cs → SafeAttr ('&' :: 'l' :: 't' :: ';' :: cs)
  | gt {cs} : SafeAttr cs → SafeAttr ('&' :: 'g' :: 't' :: ';' :: cs)
  | amp {cs} : SafeAttr cs → SafeAttr ('&' :: 'a' :: 'm' :: 'p' :: ';' :: cs)
  | quot {cs} : SafeAttr cs → SafeAttr ('&' :: 'q' :: 'u' :: 'o' :: 't' :: ';' :: cs)
  | apos {cs} : SafeAttr cs → SafeAttr ('&' :: '#' :: '3' :: '9' :: ';' :: cs)

private def escapeTextChar : Char → List Char
  | '<' => ['&', 'l', 't', ';']
  | '>' => ['&', 'g', 't', ';']
  | '&' => ['&', 'a', 'm', 'p', ';']
  | c => [c]

private def escapeAttrChar : Char → List Char
  | '<' => ['&', 'l', 't', ';']
  | '>' => ['&', 'g', 't', ';']
  | '&' => ['&', 'a', 'm', 'p', ';']
  | '"' => ['&', 'q', 'u', 'o', 't', ';']
  | '\'' => ['&', '#', '3', '9', ';']
  | c => [c]

/-- Escape `<`, `>`, and `&` in HTML text. Other characters are left unchanged. -/
def escapeText (s : String) : String :=
  String.ofList (s.toList.flatMap escapeTextChar)

/-- Escape text-node markup and both quote characters in an attribute value. -/
def escapeAttr (s : String) : String :=
  String.ofList (s.toList.flatMap escapeAttrChar)

#guard escapeText "<script>alert(1)</script>" = "&lt;script&gt;alert(1)&lt;/script&gt;"
#guard escapeText "a&b" = "a&amp;b"
#guard escapeText "plain" = "plain"
#guard escapeAttr "a&b\"c'd" = "a&amp;b&quot;c&#39;d"

private theorem escapeTextChar_safe (c : Char) {cs : List Char} (h : SafeText cs) :
    SafeText (escapeTextChar c ++ cs) := by
  unfold escapeTextChar
  split
  · exact SafeText.lt h
  · exact SafeText.gt h
  · exact SafeText.amp h
  · rename_i c hlt hgt hamp
    exact SafeText.char hlt hgt hamp h

private theorem escapeTextChars_safe : (cs : List Char) → SafeText (cs.flatMap escapeTextChar)
  | [] => by
    rw [List.flatMap_nil]
    exact SafeText.nil
  | c :: cs => by
    rw [List.flatMap_cons]
    exact escapeTextChar_safe c (escapeTextChars_safe cs)

private theorem escapeAttrChar_safe (c : Char) {cs : List Char} (h : SafeAttr cs) :
    SafeAttr (escapeAttrChar c ++ cs) := by
  unfold escapeAttrChar
  split
  · exact SafeAttr.lt h
  · exact SafeAttr.gt h
  · exact SafeAttr.amp h
  · exact SafeAttr.quot h
  · exact SafeAttr.apos h
  · rename_i c hlt hgt hamp hquot hapos
    exact SafeAttr.char hlt hgt hamp hquot hapos h

private theorem escapeAttrChars_safe : (cs : List Char) → SafeAttr (cs.flatMap escapeAttrChar)
  | [] => by
    rw [List.flatMap_nil]
    exact SafeAttr.nil
  | c :: cs => by
    rw [List.flatMap_cons]
    exact escapeAttrChar_safe c (escapeAttrChars_safe cs)

/-- Escaped text is `SafeText`: no `<` or `>`, and `&` only inside `&lt;`, `&gt;`, or `&amp;`. -/
theorem escapeText_no_markup (s : String) : SafeText (escapeText s).toList := by
  simp only [escapeText, String.toList_ofList]
  exact escapeTextChars_safe s.toList

/-- An escaped attribute value is `SafeAttr`: no `<`, `>`, `"`, or `'`, and `&` only inside an entity. -/
theorem escapeAttr_no_markup (s : String) : SafeAttr (escapeAttr s).toList := by
  simp only [escapeAttr, String.toList_ofList]
  exact escapeAttrChars_safe s.toList

theorem SafeText.no_lt_gt {cs : List Char} (h : SafeText cs) :
    ∀ c ∈ cs, c ≠ '<' ∧ c ≠ '>' := by
  induction h with
  | nil =>
    intro c hc
    cases hc
  | char hlt hgt _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨hlt, hgt⟩
    · exact ih c hmem
  | lt _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hmem <;> first | decide | exact ih c hmem
  | gt _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hmem <;> first | decide | exact ih c hmem
  | amp _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | hmem <;> first | decide | exact ih c hmem

/-- `<` and `>` do not occur in escaped text. `&` occurs only inside an entity (`SafeText`). -/
theorem escapeText_no_lt_gt (s : String) :
    ∀ c ∈ (escapeText s).toList, c ≠ '<' ∧ c ≠ '>' :=
  SafeText.no_lt_gt (escapeText_no_markup s)

theorem SafeAttr.no_delim {cs : List Char} (h : SafeAttr cs) :
    ∀ c ∈ cs, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  induction h with
  | nil =>
    intro c hc
    cases hc
  | char hlt hgt _ hquot hapos _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨hlt, hgt, hquot, hapos⟩
    · exact ih c hmem
  | lt _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hmem <;>
      first | decide | exact ih c hmem
  | gt _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hmem <;>
      first | decide | exact ih c hmem
  | amp _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | hmem <;>
      first | decide | exact ih c hmem
  | quot _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hmem <;>
      first | decide | exact ih c hmem
  | apos _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | hmem <;>
      first | decide | exact ih c hmem

/-- `"`, `'`, `<`, and `>` do not occur in an escaped attribute value. -/
theorem escapeAttr_no_delim (s : String) :
    ∀ c ∈ (escapeAttr s).toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' :=
  SafeAttr.no_delim (escapeAttr_no_markup s)

end Web
