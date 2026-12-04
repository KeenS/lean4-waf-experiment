/-
Body framing (RFC 9112 §6). A message uses one delimiter: `Content-Length` or
`Transfer-Encoding: chunked`. `apply` drops any framing headers already present
and installs exactly one, so the two cannot both describe the body.
-/

import Std.Data.String.ToNat
import Web.Http.Parse
import Web.Http.Serialize

namespace Web.Http

/-- How a body is delimited on the wire. -/
inductive Framing where
  | contentLength
  | chunked
  deriving BEq, Repr, DecidableEq, Inhabited

private def hexChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Lower-case hex, no leading zeros except for `0`. -/
private def toHex (n : Nat) : String :=
  if n = 0 then "0" else String.ofList (go (n + 1) n [])
where
  go (fuel n : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      if n = 0 then acc
      else go fuel (n / 16) (hexChar (n % 16) :: acc)

private def field (name : HeaderName) (value : String) : Field :=
  match FieldValue.of? value with
  | some v => { name, value := v }
  | none => { name := HeaderName.contentLength, value := FieldValue.empty }

private theorem digit_isVChar {c : Char} (h : c.isDigit = true) : isVChar c = true := by
  simp only [Char.isDigit, Bool.and_eq_true_iff, UInt32.le_iff_toNat_le, Char.toNat_val] at h
  have h0 : '0'.toNat = 48 := by decide
  have h9 : '9'.toNat = 57 := by decide
  have hlo : 48 ≤ c.toNat := by simpa [h0] using h.1
  have hhi : c.toNat ≤ 57 := by simpa [h9] using h.2
  have : 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E := by omega
  simpa [isVChar, Bool.and_eq_true_iff] using this

private theorem repr_fieldOk (n : Nat) : fieldOk (toString n) = true := by
  have hdigits : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true :=
    fun _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hall : (Nat.toDigits 10 n).all isFieldChar = true := by
    rw [List.all_eq_true]
    intro c hc
    simp [isFieldChar, digit_isVChar (hdigits c hc)]
  cases hcs : Nat.toDigits 10 n with
  | nil => exact absurd hcs Nat.toDigits_ne_nil
  | cons c cs =>
    have hhead : isVChar c = true := digit_isVChar (hdigits c (by simp [hcs]))
    have hlast : isVChar ((c :: cs).getLast (by simp)) = true :=
      digit_isVChar (hdigits _ (by simp [hcs]))
    rw [hcs, List.all_cons, Bool.and_eq_true_iff, List.all_eq_true] at hall
    simp [fieldOk, Nat.toList_repr, hcs, hall.1, hhead, List.getLast?_eq_some_getLast, hlast]
    exact hall.2

/-- `Content-Length` whose value is the decimal length. -/
def contentLengthField (n : Nat) : Field :=
  field HeaderName.contentLength (toString n)

theorem contentLengthField_toNat (n : Nat) :
    (contentLengthField n).name = HeaderName.contentLength ∧
      (contentLengthField n).value.value.toNat? = some n := by
  have hok := repr_fieldOk n
  rw [Nat.toString_eq_repr] at hok
  simp [contentLengthField, field, FieldValue.of?, hok, Nat.toNat?_repr]

/-- A single `Transfer-Encoding: chunked` field. -/
def chunkedField : Field :=
  field HeaderName.transferEncoding "chunked"

/-- `chunked-body` with one data chunk, or only the last chunk when `body` is empty. -/
def encodeChunked (body : ByteArray) : ByteArray :=
  if body.isEmpty then
    "0\r\n\r\n".toByteArray
  else
    (toHex body.size ++ "\r\n").toByteArray ++ body ++ "\r\n0\r\n\r\n".toByteArray

private def isFraming (f : Field) : Bool :=
  f.name == HeaderName.contentLength || f.name == HeaderName.transferEncoding

/-- Drop `Content-Length` and `Transfer-Encoding`. Other fields stay, in order. -/
def dropFraming (hs : List Field) : List Field :=
  hs.filter fun f => !isFraming f

/-- One framing header, and the body bytes that follow the header block. -/
def apply (framing : Framing) (headers : List Field) (body : ByteArray) : List Field × ByteArray :=
  let headers := dropFraming headers
  match framing with
  | .contentLength => (headers ++ [contentLengthField body.size], body)
  | .chunked => (headers ++ [chunkedField], encodeChunked body)

/-- Serialize `r`, replacing whatever framing it had with `framing`. -/
def serializeFramed (framing : Framing) (r : Response) : ByteArray :=
  let (headers, body) := apply framing r.headers r.body
  serializeResponse { r with headers, body }

private theorem fieldValues_append (a b : List Field) (name : HeaderName) :
    fieldValues (a ++ b) name = fieldValues a name ++ fieldValues b name := by
  simp [fieldValues]

private theorem fieldValues_miss {hs : List Field} {name : HeaderName}
    (h : ∀ f ∈ hs, (f.name == name) = false) : fieldValues hs name = [] := by
  induction hs with
  | nil => rfl
  | cons f fs ih =>
    have hf : (f.name == name) = false := h f List.mem_cons_self
    simp only [fieldValues, List.filterMap_cons, hf]
    exact ih (fun g hg => h g (List.mem_cons_of_mem f hg))

private theorem dropFraming_clear (hs : List Field) (f : Field) (hf : f ∈ dropFraming hs) :
    (f.name == HeaderName.contentLength) = false ∧
      (f.name == HeaderName.transferEncoding) = false := by
  simp [dropFraming, List.mem_filter, isFraming] at hf
  exact hf.2

private theorem cl_ne_te :
    (HeaderName.contentLength == HeaderName.transferEncoding) = false := by
  native_decide

private theorem fieldValues_singleton_exclusive (f : Field) :
    fieldValues [f] HeaderName.contentLength = [] ∨
      fieldValues [f] HeaderName.transferEncoding = [] := by
  by_cases h : (f.name == HeaderName.contentLength) = true
  · right
    have hc : canon f.name.value = canon HeaderName.contentLength.value :=
      beq_iff_eq.mp (by simpa [BEq.beq, HeaderName.eqIgnoreCase] using h)
    have hne : (f.name == HeaderName.transferEncoding) = false := by
      simpa [BEq.beq, HeaderName.eqIgnoreCase, hc] using cl_ne_te
    simp [fieldValues, hne]
  · left
    have h' : (f.name == HeaderName.contentLength) = false := by
      simpa [Bool.not_eq_true] using h
    simp [fieldValues, h']

/-- Headers from `apply` carry one delimiter. `Content-Length` and
`Transfer-Encoding` are not both present, so chunked framing and a length cannot both describe the body. -/
theorem apply_oneFraming (framing : Framing) (headers : List Field) (body : ByteArray) :
    fieldValues (apply framing headers body).1 HeaderName.contentLength = [] ∨
      fieldValues (apply framing headers body).1 HeaderName.transferEncoding = [] := by
  have hcl := fieldValues_miss (fun f hf => (dropFraming_clear headers f hf).1)
  have hte := fieldValues_miss (fun f hf => (dropFraming_clear headers f hf).2)
  cases framing with
  | contentLength =>
    simpa [apply, fieldValues_append, hcl, hte, List.append_nil] using
      fieldValues_singleton_exclusive (contentLengthField body.size)
  | chunked =>
    simpa [apply, fieldValues_append, hcl, hte, List.append_nil] using
      fieldValues_singleton_exclusive chunkedField

private def bothFramings (hs : List Field) : Bool :=
  hs.any isFraming &&
    (hs.filter isFraming).any (fun f => f.name == HeaderName.contentLength) &&
      (hs.filter isFraming).any (fun f => f.name == HeaderName.transferEncoding)

private def headerBlock : List Field → String
  | [] => ""
  | f :: fs => f.name.value ++ ": " ++ f.value.value ++ "\r\n" ++ headerBlock fs

private def postBytes (headers : List Field) (body : ByteArray) : ByteArray :=
  ("POST / HTTP/1.1\r\n" ++ headerBlock headers ++ "\r\n").toByteArray ++ body

private def accepts (framing : Framing) (body : ByteArray) (req : Request) : Bool :=
  let (headers, wire) := apply framing [] body
  let bytes := postBytes headers wire
  parseRequest bytes == .done req bytes.size

private def bytes (n : Nat) (b : UInt8) : ByteArray :=
  (List.replicate n b).toByteArray

#guard (contentLengthField 0).value.value == "0"
#guard (contentLengthField 2).value.value == "2"
#guard (contentLengthField 10).value.value == "10"
#guard encodeChunked ByteArray.empty == "0\r\n\r\n".toByteArray
#guard encodeChunked "hello".toByteArray == "5\r\nhello\r\n0\r\n\r\n".toByteArray
#guard encodeChunked (bytes 16 0x61) ==
  "10\r\n".toByteArray ++ bytes 16 0x61 ++ "\r\n0\r\n\r\n".toByteArray
#guard encodeChunked (bytes 255 1) ==
  "ff\r\n".toByteArray ++ bytes 255 1 ++ "\r\n0\r\n\r\n".toByteArray
#guard !bothFramings (apply .contentLength [chunkedField, contentLengthField 9] "ab".toByteArray).1
#guard !bothFramings (apply .chunked [chunkedField, contentLengthField 9] "ab".toByteArray).1
#guard (apply .contentLength [chunkedField] "ab".toByteArray).1 == [contentLengthField 2]
#guard (apply .chunked [contentLengthField 5] "ab".toByteArray).2 == encodeChunked "ab".toByteArray

#guard serializeFramed .contentLength (Response.ok "hi".toByteArray) ==
  "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi".toByteArray
#guard serializeFramed .contentLength (Response.ok ByteArray.empty) ==
  "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n".toByteArray
#guard serializeFramed .chunked (Response.ok "hi".toByteArray) ==
  "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n0\r\n\r\n".toByteArray
#guard serializeFramed .chunked (Response.ok ByteArray.empty) ==
  "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n".toByteArray
#guard serializeFramed .contentLength {
    status := Status.ok
    headers := [field HeaderName.contentType "text/plain", contentLengthField 99]
    body := "no".toByteArray
  } == "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nno".toByteArray

#guard accepts .contentLength "hi".toByteArray
  (Request.post Target.root "hi".toByteArray [contentLengthField 2])
#guard accepts .contentLength ByteArray.empty
  (Request.post Target.root ByteArray.empty [contentLengthField 0])
#guard accepts .chunked "hello".toByteArray
  (Request.post Target.root "hello".toByteArray [chunkedField])
#guard accepts .chunked ByteArray.empty
  (Request.post Target.root ByteArray.empty [chunkedField])
#guard accepts .chunked ⟨#[0, 255]⟩
  (Request.post Target.root ⟨#[0, 255]⟩ [chunkedField])
#guard accepts .contentLength (bytes 16 0x61)
  (Request.post Target.root (bytes 16 0x61) [contentLengthField 16])

end Web.Http
