/-
HTTP header names and field values (RFC 9110 §5.5).
A name is a non-empty token. `==` compares names by ASCII case, not by spelling.
A field value is empty or VCHAR with only interior SP / HTAB, so it cannot contain CR or LF.
-/

namespace Web.Http

/-- `tchar` from RFC 9110: ALPHA / DIGIT / the listed marks. -/
def isTChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit ||
    c = '!' || c = '#' || c = '$' || c = '%' || c = '&' || c = '\'' ||
    c = '*' || c = '+' || c = '-' || c = '.' || c = '^' || c = '_' ||
    c = '`' || c = '|' || c = '~'

/-- Non-empty token. -/
def tokenOk (s : String) : Bool :=
  !s.isEmpty && s.toList.all isTChar

theorem tokenOk_spec (s : String) (h : tokenOk s = true) :
    (!s.isEmpty) = true ∧ ∀ c ∈ s.toList, isTChar c = true := by
  simpa [tokenOk, Bool.and_eq_true_iff, List.all_eq_true] using h

/-- VCHAR, `%x21-7E`. -/
def isVChar (c : Char) : Bool :=
  0x21 ≤ c.toNat && c.toNat ≤ 0x7E

/-- `field-vchar / SP / HTAB`, ASCII only. -/
def isFieldChar (c : Char) : Bool :=
  isVChar c || c = ' ' || c = '\t'

/-- Empty, or field characters with a VCHAR at each end. -/
def fieldOk (s : String) : Bool :=
  let cs := s.toList
  cs.all isFieldChar &&
    (match cs.head? with
      | none => true
      | some c => isVChar c) &&
    (match cs.getLast? with
      | none => true
      | some c => isVChar c)

/-- ASCII case fold. Only `A`–`Z` move. -/
def lowerAscii (c : Char) : Char :=
  if 'A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'Z'.toNat then
    Char.ofNat (c.toNat + 32)
  else
    c

/-- Case-folded characters of a string. -/
def canon (s : String) : List Char :=
  s.toList.map lowerAscii

/-- A header field name. -/
structure HeaderName where
  value : String
  ok : tokenOk value = true

namespace HeaderName

/-- Case-insensitive comparison. This is not propositional equality of the spelling. -/
def eqIgnoreCase (a b : HeaderName) : Bool :=
  canon a.value == canon b.value

instance : BEq HeaderName where
  beq := eqIgnoreCase

instance : ToString HeaderName where
  toString a := a.value

def of? (s : String) : Option HeaderName :=
  if h : tokenOk s = true then
    some ⟨s, h⟩
  else
    none

theorem of?_self (n : HeaderName) : of? n.value = some n := by
  rw [of?, dite_eq_left n.ok]

theorem eqIgnoreCase_iff (a b : HeaderName) :
    a.eqIgnoreCase b = true ↔ canon a.value = canon b.value := by
  simp [eqIgnoreCase, beq_iff_eq]

/-- Valid tokens with the same ASCII case-fold compare equal. -/
theorem of?_eqIgnoreCase (s t : String) (hs : tokenOk s = true) (ht : tokenOk t = true)
    (h : canon s = canon t) : of? s == of? t := by
  simp only [of?, hs, ht]
  show eqIgnoreCase ⟨s, hs⟩ ⟨t, ht⟩ = true
  simp [eqIgnoreCase, h]

def contentType : HeaderName where
  value := "Content-Type"
  ok := by native_decide

def contentLength : HeaderName where
  value := "Content-Length"
  ok := by native_decide

def host : HeaderName where
  value := "Host"
  ok := by native_decide

def transferEncoding : HeaderName where
  value := "Transfer-Encoding"
  ok := by native_decide

#guard of? "Content-Type" == of? "content-type"
#guard of? "Content-Type" == some contentType
#guard contentType != contentLength
#guard of? "Content Type" = none
#guard of? "" = none

end HeaderName

/-- A header field value. -/
structure FieldValue where
  value : String
  ok : fieldOk value = true

namespace FieldValue

instance : BEq FieldValue where
  beq a b := a.value == b.value

instance : ToString FieldValue where
  toString v := v.value

def of? (s : String) : Option FieldValue :=
  if h : fieldOk s = true then
    some ⟨s, h⟩
  else
    none

theorem of?_self (v : FieldValue) : of? v.value = some v := by
  rw [of?, dite_eq_left v.ok]

def empty : FieldValue where
  value := ""
  ok := by native_decide

#guard (of? "text/html; charset=utf-8").isSome
#guard (of? " leading").isNone
#guard (of? "trailing ").isNone
#guard (of? "bad\r\n").isNone
#guard of? "" == some empty

end FieldValue

/-- One header field. -/
structure Field where
  name : HeaderName
  value : FieldValue

/-- First value whose name matches `name`, ignoring ASCII case. -/
def lookup (hs : List Field) (name : HeaderName) : Option FieldValue :=
  match hs with
  | [] => none
  | f :: rest =>
    if f.name.eqIgnoreCase name then some f.value else lookup rest name

theorem lookup_eqIgnoreCase (hs : List Field) (a b : HeaderName) (h : a.eqIgnoreCase b = true) :
    lookup hs a = lookup hs b := by
  induction hs with
  | nil => rfl
  | cons f rest ih =>
    simp only [lookup]
    have hsame : (f.name.eqIgnoreCase a) = (f.name.eqIgnoreCase b) := by
      have hc : canon a.value = canon b.value := (HeaderName.eqIgnoreCase_iff a b).mp h
      simp [HeaderName.eqIgnoreCase, hc]
    simp [hsame]
    split
    · rfl
    · exact ih

end Web.Http
