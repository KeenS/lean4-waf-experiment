/-
HTTP status codes. A code is three digits, 100 through 999 (RFC 9112).
A reason phrase is HTAB, SP, or VCHAR, so it cannot contain CR or LF (RFC 9110).
-/

namespace Web.Http

/-- HTAB / SP / VCHAR. This is the ASCII reason-phrase class. -/
def isReasonChar (c : Char) : Bool :=
  c = '\t' || c = ' ' || (0x21 ≤ c.toNat && c.toNat ≤ 0x7E)

/-- `true` when every character of `s` may appear in a reason phrase. Empty is allowed. -/
def phraseOk (s : String) : Bool :=
  s.toList.all isReasonChar

theorem phraseOk_spec (s : String) (h : phraseOk s = true) :
    ∀ c ∈ s.toList, isReasonChar c := by
  simpa [phraseOk, List.all_eq_true] using h

/-- A three-digit status code and its reason phrase. -/
structure Status where
  code : Nat
  code_threeDigit : 100 ≤ code ∧ code ≤ 999
  phrase : String
  phrase_ok : phraseOk phrase = true

namespace Status

private def digitChar : Nat → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'
  | _ => '0'

/-- The three digits of the code, as on the status line. -/
def codeText (s : Status) : String :=
  let n := s.code
  String.ofList [digitChar (n / 100), digitChar ((n / 10) % 10), digitChar (n % 10)]

/-- `code SP reason-phrase`, without the HTTP version or CRLF. -/
def toString (s : Status) : String :=
  s.codeText ++ " " ++ s.phrase

/-- One decimal digit, or `none`. -/
def decodeDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else none

private theorem digitChar_toNat {d : Nat} (h : d < 10) :
    (digitChar d).toNat = '0'.toNat + d := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem decodeDigit_digitChar {d : Nat} (h : d < 10) :
    decodeDigit (digitChar d) = some d := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The code text is three digits, and they decode to the code. -/
theorem decode_codeText (s : Status) :
    ∃ c1 c2 c3,
      s.codeText.toList = [c1, c2, c3] ∧
      decodeDigit c1 = some (s.code / 100) ∧
      decodeDigit c2 = some ((s.code / 10) % 10) ∧
      decodeDigit c3 = some (s.code % 10) ∧
      s.code = 100 * (s.code / 100) + 10 * ((s.code / 10) % 10) + s.code % 10 := by
  have hbounds := s.code_threeDigit
  have h1 : s.code / 100 < 10 := by omega
  have h2 : (s.code / 10) % 10 < 10 := by omega
  have h3 : s.code % 10 < 10 := by omega
  refine ⟨digitChar (s.code / 100), digitChar ((s.code / 10) % 10), digitChar (s.code % 10), ?_, ?_, ?_, ?_, ?_⟩
  · simp [codeText]
  · exact decodeDigit_digitChar h1
  · exact decodeDigit_digitChar h2
  · exact decodeDigit_digitChar h3
  · omega

private theorem digitChar_safe {d : Nat} (h : d < 10) :
    (digitChar d).toNat ≤ 127 ∧ digitChar d ≠ '\r' ∧ digitChar d ≠ '\n' ∧ digitChar d ≠ ':' := by
  have hnat := digitChar_toNat h
  have h0 : '0'.toNat = 48 := by decide
  have hr : '\r'.toNat = 13 := by decide
  have hn : '\n'.toNat = 10 := by decide
  have hc : ':'.toNat = 58 := by decide
  have hval : (digitChar d).toNat = 48 + d := by rw [hnat, h0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · intro eq
    have : (digitChar d).toNat = 13 := by rw [eq, hr]
    omega
  · intro eq
    have : (digitChar d).toNat = 10 := by rw [eq, hn]
    omega
  · intro eq
    have : (digitChar d).toNat = 58 := by rw [eq, hc]
    omega

theorem codeText_safe (s : Status) :
    ∀ c ∈ s.codeText.toList, c.toNat ≤ 127 ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ':' := by
  intro c hc
  have hbounds := s.code_threeDigit
  have hlist : s.codeText.toList =
      [digitChar (s.code / 100), digitChar ((s.code / 10) % 10), digitChar (s.code % 10)] := by
    simp [codeText]
  simp only [hlist, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact digitChar_safe (d := s.code / 100) (by omega)
  · exact digitChar_safe (d := (s.code / 10) % 10) (by omega)
  · exact digitChar_safe (d := s.code % 10) (by omega)

instance : ToString Status where
  toString := toString

/-- `none` when the code is not three digits or the phrase contains a forbidden character. -/
def of? (code : Nat) (phrase : String) : Option Status :=
  if hc : 100 ≤ code ∧ code ≤ 999 then
    if hp : phraseOk phrase = true then
      some { code, code_threeDigit := hc, phrase, phrase_ok := hp }
    else
      none
  else
    none

theorem of?_self (s : Status) : of? s.code s.phrase = some s := by
  rw [of?, dite_eq_left s.code_threeDigit, dite_eq_left s.phrase_ok]

def ok : Status where
  code := 200
  code_threeDigit := by decide
  phrase := "OK"
  phrase_ok := by native_decide

def badRequest : Status where
  code := 400
  code_threeDigit := by decide
  phrase := "Bad Request"
  phrase_ok := by native_decide

def notFound : Status where
  code := 404
  code_threeDigit := by decide
  phrase := "Not Found"
  phrase_ok := by native_decide

def conflict : Status where
  code := 409
  code_threeDigit := by decide
  phrase := "Conflict"
  phrase_ok := by native_decide

def unauthorized : Status where
  code := 401
  code_threeDigit := by decide
  phrase := "Unauthorized"
  phrase_ok := by native_decide

def methodNotAllowed : Status where
  code := 405
  code_threeDigit := by decide
  phrase := "Method Not Allowed"
  phrase_ok := by native_decide

def internalServerError : Status where
  code := 500
  code_threeDigit := by decide
  phrase := "Internal Server Error"
  phrase_ok := by native_decide

instance : Inhabited Status where
  default := ok

instance : BEq Status where
  beq a b := a.code == b.code && a.phrase == b.phrase

#guard toString ok = "200 OK"
#guard toString notFound = "404 Not Found"
#guard of? 99 "OK" = none
#guard of? 1000 "OK" = none
#guard of? 200 "OK\r\n" = none
#guard of? 204 "" == some { code := 204, code_threeDigit := by decide, phrase := "", phrase_ok := by native_decide }

end Status

end Web.Http
