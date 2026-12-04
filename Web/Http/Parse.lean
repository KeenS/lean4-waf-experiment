/-
Total HTTP/1.1 request parser (RFC 9112).

`needMore` means the buffer ends before a complete request or a definite failure.
`error` means the buffer is already not a request this codec accepts, and appending
more bytes does not change that. `done` is one complete request and the number of
bytes it consumed; bytes after that count are a pipelined tail. Only `GET`, `HEAD`,
`POST`, and `PUT` of an origin-form target are accepted.
A body is delimited by one of `Content-Length` or `Transfer-Encoding: chunked`,
never both. With neither, the body is empty.
-/

import Web.Http.Message

namespace Web.Http

/-- Result of parsing one buffer. The function is total: every input is one of these. -/
inductive ParseResult (α : Type) where
  | done (value : α)
  | needMore
  | error (reason : String)
  deriving BEq

/-- `OWS`: space or horizontal tab. -/
def isOwsChar (c : Char) : Bool :=
  c == ' ' || c == '\t'

/-- One hex digit, or `none`. -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Value of a hex string. Empty is `none`. A later non-hex does not change the value. -/
def hexValue? : List Char → Option Nat
  | [] => none
  | c :: cs =>
    match hexDigit? c with
    | none => none
    | some d => some (go d cs)
where
  go (acc : Nat) : List Char → Nat
    | [] => acc
    | c :: cs =>
      match hexDigit? c with
      | some d => go (acc * 16 + d) cs
      | none => acc

/-- `qdtext`, ASCII only (no obs-text). -/
def isQdText (c : Char) : Bool :=
  c == '\t' || c == ' ' || c == '!' ||
    (0x23 ≤ c.toNat && c.toNat ≤ 0x5B) ||
    (0x5D ≤ c.toNat && c.toNat ≤ 0x7E)

/-- Scanner state for `chunk-ext` (RFC 9112). BWS is allowed only where the grammar puts it. -/
inductive ChunkExt where
  | between
  | bwsSemi
  | owsName
  | name
  | bwsEq
  | valStart
  | tokenVal
  | afterVal
  | quote
  | quoteEsc

def chunkExtGo : ChunkExt → List Char → Bool
  | .between, [] => true
  | .between, ';' :: cs => chunkExtGo .owsName cs
  | .between, c :: cs =>
    if isOwsChar c then chunkExtGo .bwsSemi cs else false
  | .bwsSemi, [] => false
  | .bwsSemi, ';' :: cs => chunkExtGo .owsName cs
  | .bwsSemi, c :: cs =>
    if isOwsChar c then chunkExtGo .bwsSemi cs else false
  | .owsName, [] => false
  | .owsName, c :: cs =>
    if isOwsChar c then chunkExtGo .owsName cs
    else if isTChar c then chunkExtGo .name cs
    else false
  | .name, [] => true
  | .name, '=' :: cs => chunkExtGo .valStart cs
  | .name, ';' :: cs => chunkExtGo .owsName cs
  | .name, c :: cs =>
    if isTChar c then chunkExtGo .name cs
    else if isOwsChar c then chunkExtGo .bwsEq cs
    else false
  | .bwsEq, [] => false
  | .bwsEq, '=' :: cs => chunkExtGo .valStart cs
  | .bwsEq, ';' :: cs => chunkExtGo .owsName cs
  | .bwsEq, c :: cs =>
    if isOwsChar c then chunkExtGo .bwsEq cs else false
  | .valStart, [] => false
  | .valStart, '"' :: cs => chunkExtGo .quote cs
  | .valStart, c :: cs =>
    if isOwsChar c then chunkExtGo .valStart cs
    else if isTChar c then chunkExtGo .tokenVal cs
    else false
  | .tokenVal, [] => true
  | .tokenVal, ';' :: cs => chunkExtGo .owsName cs
  | .tokenVal, c :: cs =>
    if isTChar c then chunkExtGo .tokenVal cs
    else if isOwsChar c then chunkExtGo .bwsSemi cs
    else false
  | .afterVal, [] => true
  | .afterVal, ';' :: cs => chunkExtGo .owsName cs
  | .afterVal, c :: cs =>
    if isOwsChar c then chunkExtGo .bwsSemi cs else false
  | .quote, [] => false
  | .quote, '"' :: cs => chunkExtGo .afterVal cs
  | .quote, '\\' :: cs => chunkExtGo .quoteEsc cs
  | .quote, c :: cs =>
    if isQdText c then chunkExtGo .quote cs else false
  | .quoteEsc, [] => false
  | .quoteEsc, c :: cs =>
    if c == '\t' || c == ' ' || isVChar c then chunkExtGo .quote cs else false

/-- `chunk-ext`, including the empty extension. -/
def chunkExtOk (cs : List Char) : Bool :=
  chunkExtGo .between cs

/-- How the body of one request is delimited. `empty` covers a missing length and `Content-Length: 0`. -/
inductive LengthPlan where
  | empty
  | fixed (n : Nat)
  | chunked

def fieldValues (hs : List Field) (name : HeaderName) : List String :=
  hs.filterMap fun f => if f.name == name then some f.value.value else none

/-- `Content-Length` or a single `chunked`, but not both. -/
def lengthPlan (hs : List Field) : Except String LengthPlan :=
  let te := fieldValues hs HeaderName.transferEncoding
  let cl := fieldValues hs HeaderName.contentLength
  match te, cl with
  | _ :: _, _ :: _ => .error "both Content-Length and Transfer-Encoding"
  | _ :: _ :: _, [] => .error "multiple Transfer-Encoding"
  | [v], [] =>
    if canon v == canon "chunked" then .ok .chunked
    else .error "unsupported Transfer-Encoding"
  | [], [] => .ok .empty
  | [], v :: vs =>
    match v.toNat? with
    | none => .error "bad Content-Length"
    | some n =>
      if vs.all (fun w => w.toNat? == some n) then
        if n = 0 then .ok .empty else .ok (.fixed n)
      else if vs.all (fun w => (w.toNat?).isSome) then .error "disagreeing Content-Length"
      else .error "bad Content-Length"

/-- Framing fields a trailer must not set. -/
def forbiddenTrailerName (n : HeaderName) : Bool :=
  n == HeaderName.contentLength || n == HeaderName.transferEncoding || n == HeaderName.host

def bCR : UInt8 := 13
def bLF : UInt8 := 10

/-- ASCII bytes of a string, one `UInt8` per `Char.toUInt8`. -/
def asciiOf (s : String) : List UInt8 :=
  s.toList.map (·.toUInt8)

/-- Decode bytes below 128. Any other byte is `none`. -/
def decodeAscii (bs : List UInt8) : Option String :=
  if bs.all (fun b => b.toNat < 128) then
    some (String.ofList (bs.map fun b => Char.ofNat b.toNat))
  else
    none

def crlf : List UInt8 := [bCR, bLF]

/-- One field line, without the trailing CRLF. OWS surrounds the value. -/
def FieldLine (f : Field) (line : List UInt8) : Prop :=
  ∃ pre post,
    (∀ b ∈ pre, b = 32 ∨ b = 9) ∧ (∀ b ∈ post, b = 32 ∨ b = 9) ∧
      line = asciiOf f.name.value ++ [58] ++ pre ++ asciiOf f.value.value ++ post

/-- Header lines in order. Each line includes its CRLF. No blank line. -/
inductive HeaderBytes : List Field → List UInt8 → Prop where
  | nil : HeaderBytes [] []
  | cons (f : Field) (fs : List Field) (line rest : List UInt8)
      (hl : FieldLine f line) (hr : HeaderBytes fs rest) :
      HeaderBytes (f :: fs) (line ++ crlf ++ rest)

/-- Nonempty hex digits whose value is `n`, and nothing else. -/
def hexOf (bs : List UInt8) (n : Nat) : Prop :=
  ∃ s, decodeAscii bs = some s ∧ s.toList ≠ [] ∧
    (∀ c ∈ s.toList, (hexDigit? c).isSome) ∧ hexValue? s.toList = some n

/-- A `chunk-ext` that does not start with a hex digit. Later hex digits belong to the extension. -/
def extOf (bs : List UInt8) : Prop :=
  ∃ s, decodeAscii bs = some s ∧ chunkExtOk s.toList = true ∧
    match s.toList with
    | [] => True
    | c :: _ => (hexDigit? c).isNone = true

/-- Chunked body bytes, the decoded data, and the trailer fields. -/
inductive ChunkBytes : List UInt8 → List UInt8 → List Field → Prop where
  | last (hex ext trailers : List UInt8) (ts : List Field)
      (hh : hexOf hex 0) (he : extOf ext) (ht : HeaderBytes ts trailers) :
      ChunkBytes (hex ++ ext ++ crlf ++ trailers ++ crlf) [] ts
  | more (n : Nat) (hex ext data rest dec restDec : List UInt8) (ts : List Field)
      (hn : n ≠ 0) (hh : hexOf hex n) (he : extOf ext)
      (hlen : data.length = n) (hr : ChunkBytes rest restDec ts) :
      ChunkBytes (hex ++ ext ++ crlf ++ data ++ crlf ++ rest) (data ++ restDec) ts

/-- Body wire bytes for one length plan. `dec` is the decoded body. Trailers are empty unless chunked. -/
inductive BodyBytes : List Field → List UInt8 → List UInt8 → List Field → Prop where
  | empty (hs : List Field) (h : lengthPlan hs = .ok .empty) :
      BodyBytes hs [] [] []
  | fixed (hs : List Field) (n : Nat) (raw : List UInt8)
      (h : lengthPlan hs = .ok (.fixed n)) (hlen : raw.length = n) :
      BodyBytes hs raw raw []
  | chunked (hs : List Field) (wire dec : List UInt8) (ts : List Field)
      (h : lengthPlan hs = .ok .chunked) (hc : ChunkBytes wire dec ts)
      (safe : ∀ f ∈ ts, forbiddenTrailerName f.name = false) :
      BodyBytes hs wire dec ts

/-- CRLF pairs ignored before the request-line (RFC 9112 §2.2). -/
inductive Leading : List UInt8 → Prop where
  | nil : Leading []
  | crlf (rest : List UInt8) (h : Leading rest) : Leading (13 :: 10 :: rest)

/-- `wire` is one RFC 9112 request this codec accepts, and it denotes `req`. -/
def requestGrammar (wire : List UInt8) (req : Request) : Prop :=
  ∃ lead line headers body main ts dec,
    wire = lead ++ line ++ crlf ++ headers ++ crlf ++ body ∧
    Leading lead ∧
    line = asciiOf (req.method.toString ++ " " ++ req.target.toString ++ " " ++ version) ∧
    HeaderBytes main headers ∧
    BodyBytes main body dec ts ∧
    req.headers = main ++ ts ∧
    req.body = dec.toByteArray

namespace Parse

private def bCR : UInt8 := 13
private def bLF : UInt8 := 10

private def isWsp (c : Char) : Bool :=
  c == ' ' || c == '\t'

private def uint8sToString? (bs : List UInt8) : Option String :=
  decodeAscii bs

private def trimOws (cs : List Char) : List Char :=
  let cs := cs.dropWhile isWsp
  cs.reverse.dropWhile isWsp |>.reverse

private def parseField (s : String) : Except String Field :=
  match s.toList with
  | [] => .error "empty header"
  | c :: _ =>
    if isWsp c then .error "obs-fold"
    else
      let (name, rest) := s.toList.span (· != ':')
      match rest with
      | ':' :: value =>
        match HeaderName.of? (String.ofList name), FieldValue.of? (String.ofList (trimOws value)) with
        | some n, some v => .ok { name := n, value := v }
        | none, _ => .error "bad header name"
        | _, none => .error "bad header value"
      | _ => .error "header missing colon"

private def parseRequestLine (s : String) : Except String (Method × Target) :=
  match (s.toList.splitOn ' ').map String.ofList with
  | [m, t, v] =>
    if v != version then .error "bad version"
    else
      match Method.ofString? m with
      | none => .error "bad method"
      | some method =>
        match Target.ofOrigin? t with
        | none => .error "bad target"
        | some target => .ok (method, target)
  | _ => .error "bad request line"

private def lineOf (rev : List UInt8) : Except String String :=
  match uint8sToString? rev.reverse with
  | none => .error "non-ASCII in message head"
  | some s => .ok s

private def parseChunkSize (s : String) : Except String Nat :=
  let cs := s.toList
  let (hex, rest) := cs.span fun c => (hexDigit? c).isSome
  match hexValue? hex with
  | none => .error "bad chunk size"
  | some n =>
    if chunkExtOk rest then .ok n else .error "bad chunk extension"

private inductive BodyPlan where
  | empty
  | fixed (n : Nat)
  | chunked

private def bodyPlan (hs : List Field) : Except String BodyPlan :=
  match lengthPlan hs with
  | .ok .empty => .ok .empty
  | .ok .chunked => .ok .chunked
  | .ok (.fixed n) => .ok (.fixed n)
  | .error e => .error e

/-- Reversed body bytes, so each accepted byte is a cons. -/
private structure Msg where
  method : Method
  target : Target
  headers : List Field
  body : List UInt8

private inductive Phase where
  | start
  | startCR
  | req (acc : List UInt8)
  | reqCR (acc : List UInt8)
  | hdr (msg : Msg) (acc : List UInt8)
  | hdrCR (msg : Msg) (acc : List UInt8)
  | clBody (msg : Msg) (left : Nat)
  | chunkSize (msg : Msg) (acc : List UInt8)
  | chunkSizeCR (msg : Msg) (acc : List UInt8)
  | chunkData (msg : Msg) (left : Nat)
  | chunkCR1 (msg : Msg)
  | chunkLF (msg : Msg)
  | trailer (msg : Msg) (acc : List UInt8)
  | trailerCR (msg : Msg) (acc : List UInt8)

private def finish (msg : Msg) : ParseResult Request :=
  .done {
    method := msg.method
    target := msg.target
    headers := msg.headers
    body := msg.body.reverse.toByteArray
  }

private def go (phase : Phase) (bytes : List UInt8) : ParseResult Request :=
  match bytes with
  | [] => .needMore
  | b :: bs =>
    match phase with
    | .start =>
      if b == bCR then go .startCR bs
      else if b == bLF then .error "bare LF"
      else go (.req [b]) bs
    | .startCR =>
      if b == bLF then go .start bs
      else .error "CR not followed by LF"
    | .req acc =>
      if b == bCR then go (.reqCR acc) bs
      else if b == bLF then .error "bare LF"
      else go (.req (b :: acc)) bs
    | .reqCR acc =>
      if b == bLF then
        match lineOf acc with
        | Except.error e => .error e
        | Except.ok s =>
          match parseRequestLine s with
          | Except.error e => .error e
          | Except.ok (method, target) =>
            go (.hdr { method, target, headers := [], body := [] } []) bs
      else .error "CR not followed by LF"
    | .hdr msg acc =>
      if b == bCR then go (.hdrCR msg acc) bs
      else if b == bLF then .error "bare LF"
      else go (.hdr msg (b :: acc)) bs
    | .hdrCR msg acc =>
      if b != bLF then .error "CR not followed by LF"
      else if acc.isEmpty then
        match bodyPlan msg.headers with
        | Except.error e => .error e
        | Except.ok .empty => finish msg
        | Except.ok .chunked => go (.chunkSize msg []) bs
        | Except.ok (.fixed n) => go (.clBody msg n) bs
      else
        match lineOf acc with
        | Except.error e => .error e
        | Except.ok s =>
          match parseField s with
          | Except.error e => .error e
          | Except.ok f =>
            go (.hdr { msg with headers := msg.headers ++ [f] } []) bs
    | .clBody msg left =>
      match left with
      | 0 => finish msg
      | n + 1 =>
        let msg := { msg with body := b :: msg.body }
        if n = 0 then finish msg else go (.clBody msg n) bs
    | .chunkSize msg acc =>
      if b == bCR then go (.chunkSizeCR msg acc) bs
      else if b == bLF then .error "bare LF"
      else go (.chunkSize msg (b :: acc)) bs
    | .chunkSizeCR msg acc =>
      if b != bLF then .error "CR not followed by LF"
      else
        match lineOf acc with
        | Except.error e => .error e
        | Except.ok s =>
          match parseChunkSize s with
          | Except.error e => .error e
          | Except.ok 0 => go (.trailer msg []) bs
          | Except.ok n => go (.chunkData msg n) bs
    | .chunkData msg left =>
      match left with
      | 0 => .error "bad chunk size"
      | n + 1 =>
        let msg := { msg with body := b :: msg.body }
        if n = 0 then go (.chunkCR1 msg) bs else go (.chunkData msg n) bs
    | .chunkCR1 msg =>
      if b == bCR then go (.chunkLF msg) bs
      else if b == bLF then .error "bare LF"
      else .error "chunk data not followed by CRLF"
    | .chunkLF msg =>
      if b == bLF then go (.chunkSize msg []) bs
      else .error "CR not followed by LF"
    | .trailer msg acc =>
      if b == bCR then go (.trailerCR msg acc) bs
      else if b == bLF then .error "bare LF"
      else go (.trailer msg (b :: acc)) bs
    | .trailerCR msg acc =>
      if b != bLF then .error "CR not followed by LF"
      else if acc.isEmpty then finish msg
      else
        match lineOf acc with
        | Except.error e => .error e
        | Except.ok s =>
          match parseField s with
          | Except.error e => .error e
          | Except.ok f =>
            if forbiddenTrailerName f.name then .error "forbidden trailer"
            else go (.trailer { msg with headers := msg.headers ++ [f] } []) bs

private theorem go_start_step (b : UInt8) (bs : List UInt8) :
    go .start (b :: bs) =
      (if b == bCR then go .startCR bs
       else if b == bLF then .error "bare LF"
       else go (.req [b]) bs) := by
  rw [go.eq_2]

private theorem ascii_byte (b : UInt8) (h : b.toNat < 128) :
    (Char.ofNat b.toNat).toUInt8 = b := by
  have hv : b.toNat.isValidChar := by
    have hlt : b.toNat < 0xd800 := by omega
    simp [Nat.isValidChar, hlt]
  rw [Char.ofNat, dite_eq_left hv]
  rw [Char.toUInt8, Char.ofNatAux]
  simp [UInt32.toUInt8, UInt8.ofNat]

private theorem ascii_lt (c : Char) (h : c.toNat ≤ 127) : c.toNat < 128 := by omega

private theorem toUInt8_ascii (c : Char) (h : c.toNat ≤ 127) : c.toUInt8.toNat = c.toNat := by
  have h8 : c.val.toNat < 2 ^ 8 := by simpa [Char.toNat_val] using (by omega : c.toNat < 256)
  rw [Char.toUInt8, UInt32.toNat_toUInt8, Nat.mod_eq_of_lt h8, Char.toNat_val]

private theorem map_ascii_round (cs : List Char) (h : ∀ c ∈ cs, c.toNat ≤ 127) :
    (cs.map (·.toUInt8)).map (fun b => Char.ofNat b.toNat) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.toNat ≤ 127 := h c (by simp)
    have hnat := toUInt8_ascii c hc
    simp [hnat, Char.ofNat_toNat, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem decode_asciiOf (s : String) (h : ∀ c ∈ s.toList, c.toNat ≤ 127) :
    decodeAscii (asciiOf s) = some s := by
  have hall : (asciiOf s).all (fun b => b.toNat < 128) = true := by
    rw [asciiOf, List.all_eq_true]
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have hc127 : c.toNat ≤ 127 := h c hc
    exact decide_eq_true (by rw [toUInt8_ascii c hc127]; omega)
  unfold decodeAscii
  rw [hall]
  simp [asciiOf, map_ascii_round s.toList h, String.ofList_toList]

private theorem bytes_of_chars (bs : List UInt8)
    (h : bs.all (fun b => decide (b.toNat < 128)) = true) :
    bs = (bs.map (fun b => Char.ofNat b.toNat)).map (·.toUInt8) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 128 := by
      rw [List.all_eq_true] at h
      exact of_decide_eq_true (h b (by simp))
    have ht : bs.all (fun x => decide (x.toNat < 128)) = true := by
      rw [List.all_eq_true] at h ⊢
      intro x hx
      exact h x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.map_cons, ascii_byte b hb]
    exact congrArg (b :: ·) (ih ht)

private theorem asciiOf_decode (bs : List UInt8) (s : String) (h : decodeAscii bs = some s) :
    bs = asciiOf s := by
  simp only [decodeAscii] at h
  split at h
  · rename_i hall
    injection h with hs
    rw [asciiOf, ← hs, String.toList_ofList]
    exact bytes_of_chars bs hall
  · cases h

private theorem ofNat_ascii_toNat (n : Nat) (hn : n < 128) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := by
    have hlt : n < 0xd800 := by omega
    simp [Nat.isValidChar, hlt]
  rw [Char.ofNat, dite_eq_left hv, Char.toNat, Char.ofNatAux]
  simp

private theorem decodeAscii_lt (bs : List UInt8) (s : String) (h : decodeAscii bs = some s) :
    ∀ c ∈ s.toList, c.toNat < 128 := by
  simp only [decodeAscii] at h
  split at h
  · rename_i hall
    injection h with hs
    rw [← hs, String.toList_ofList]
    intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have hb128 : b.toNat < 128 := by
      rw [List.all_eq_true] at hall
      exact of_decide_eq_true (hall b hb)
    rw [ofNat_ascii_toNat b.toNat hb128]
    exact hb128
  · cases h

private theorem decodeAscii_le (bs : List UInt8) (s : String) (h : decodeAscii bs = some s) :
    ∀ c ∈ s.toList, c.toNat ≤ 127 := by
  intro c hc
  have := decodeAscii_lt bs s h c hc
  omega

private theorem asciiOf_append (s t : String) : asciiOf (s ++ t) = asciiOf s ++ asciiOf t := by
  simp [asciiOf, String.toList_append, List.map_append]

private theorem asciiOf_ofList (cs : List Char) : asciiOf (String.ofList cs) = cs.map (·.toUInt8) := by
  simp [asciiOf, String.toList_ofList]

private theorem version_ascii : ∀ c ∈ version.toList, c.toNat ≤ 127 := by decide

private theorem space_list : (" " : String).toList = [' '] := by decide

private theorem sp_le (c : Char) (h : c = ' ') : c.toNat ≤ 127 := by
  simp [h]

private theorem request_ascii (m : Method) (t : Target) :
    ∀ c ∈ (m.toString ++ " " ++ t.toString ++ " " ++ version).toList, c.toNat ≤ 127 := by
  intro c hc
  have hlist : (m.toString ++ " " ++ t.toString ++ " " ++ version).toList =
      (m.toString.toList ++ [' ']) ++ (t.toString.toList ++ [' ']) ++ version.toList := by
    simp only [String.toList_append, space_list, List.append_assoc]
  rw [hlist] at hc
  cases hcmem : List.mem_append.mp hc with
  | inl hleft =>
    cases hleft2 : List.mem_append.mp hleft with
    | inl hm =>
      cases hm2 : List.mem_append.mp hm with
      | inl hmeth => exact Method.toString_ascii m c hmeth
      | inr hsp =>
        simp only [List.mem_singleton] at hsp
        exact sp_le c hsp
    | inr ht =>
      cases ht2 : List.mem_append.mp ht with
      | inl htgt => exact Target.toString_ascii t c htgt
      | inr hsp =>
        simp only [List.mem_singleton] at hsp
        exact sp_le c hsp
  | inr hver => exact version_ascii c hver

private theorem bne_false_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := by
  cases hb : (a == b) with
  | true => exact beq_iff_eq.mp hb
  | false => simp [bne, hb] at h

private def joinSpaces : List (List Char) → List Char
  | [] => []
  | xs :: [] => xs
  | xs :: xss => xs ++ (' ' :: joinSpaces xss)

private theorem join_ne_nil (xs : List Char) (xss : List (List Char)) (hne : xss ≠ []) :
    joinSpaces (xs :: xss) = xs ++ ' ' :: joinSpaces xss := by
  cases xss with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

private theorem join_split (xs : List Char) : joinSpaces (xs.splitOn ' ') = xs := by
  induction xs with
  | nil => simp [joinSpaces, List.splitOn_nil]
  | cons x xs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    cases hx : (x == ' ') with
    | true =>
      simp only [ite_true]
      have hx' : x = ' ' := beq_iff_eq.mp hx
      rw [join_ne_nil [] (xs.splitOn ' ') (List.splitOn_ne_nil _ _)]
      simp [ih, hx', List.nil_append]
    | false =>
      have hne := List.splitOn_ne_nil (a := ' ') xs
      cases hsp : xs.splitOn ' ' with
      | nil => exact (hne hsp).elim
      | cons hd tl =>
        simp only [List.modifyHead_cons]
        cases tl with
        | nil =>
          have ih' : hd = xs := by simpa [joinSpaces, hsp] using ih
          simp [joinSpaces, ih']
        | cons y ys =>
          have ih' : hd ++ ' ' :: joinSpaces (y :: ys) = xs := by
            simpa [joinSpaces, hsp] using ih
          simp [joinSpaces, ih', List.cons_append]

private theorem split_map_lists (s m t v : String)
    (h : (s.toList.splitOn ' ').map String.ofList = [m, t, v]) :
    s.toList.splitOn ' ' = [m.toList, t.toList, v.toList] := by
  have hm := congrArg (List.map String.toList) h
  simp only [List.map_map] at hm
  have hid : String.toList ∘ String.ofList = id := by
    funext ys
    simp [String.toList_ofList]
  rw [hid, List.map_id, List.map_cons, List.map_cons, List.map_cons, List.map_nil] at hm
  exact hm

private theorem parseRequestLine_spec (s : String) (method : Method) (target : Target)
    (h : parseRequestLine s = .ok (method, target)) :
    s = method.toString ++ " " ++ target.toString ++ " " ++ version := by
  unfold parseRequestLine at h
  split at h
  · rename_i m t v hparts
    have hvne : (v != version) = false := by
      cases hv : (v != version) with
      | true => simp [hv] at h
      | false => rfl
    simp only [hvne] at h
    simp only [Bool.false_eq_true, ite_false] at h
    cases hm : Method.ofString? m with
    | none => simp [hm] at h
    | some method' =>
      cases ht : Target.ofOrigin? t with
      | none => simp [hm, ht] at h
      | some target' =>
        simp only [hm, ht] at h
        injection h with hpair
        injection hpair with hmethod htarget
        have hmstr : m = method.toString := by
          rw [← hmethod]
          exact Method.ofString?_eq m method' hm
        have htstr : t = target.toString := by
          rw [← htarget]
          exact Target.ofOrigin?_toString t target' ht
        have hvstr : v = version := bne_false_eq hvne
        have hsp := split_map_lists s m t v hparts
        have hjoin := join_split s.toList
        rw [hsp] at hjoin
        have hlist : m.toList ++ ' ' :: (t.toList ++ ' ' :: v.toList) = s.toList := by
          simpa [joinSpaces] using hjoin
        have hs : m ++ " " ++ (t ++ " " ++ v) = s := by
          have hback := String.ofList_toList (s := s)
          rw [← hlist] at hback
          rw [String.ofList_append] at hback
          have hsp1 : String.ofList [' '] = " " := by simp
          have splitTail : String.ofList (' ' :: (t.toList ++ ' ' :: v.toList)) =
              " " ++ (t ++ " " ++ v) := by
            rw [show ' ' :: (t.toList ++ ' ' :: v.toList) =
                [' '] ++ (t.toList ++ ' ' :: v.toList) by simp, String.ofList_append, hsp1]
            rw [String.ofList_append]
            have hcons : String.ofList (' ' :: v.toList) = " " ++ v := by
              rw [show ' ' :: v.toList = [' '] ++ v.toList by simp, String.ofList_append, hsp1,
                String.ofList_toList]
            rw [hcons, String.ofList_toList, String.append_assoc]
          rw [splitTail, String.ofList_toList] at hback
          simpa [String.append_assoc] using hback
        simpa [hmstr, htstr, hvstr, String.append_assoc] using hs.symm
  · cases h

private theorem span_loop_eq (p : Char → Bool) (as acc : List Char) :
    List.span.loop p as acc = (acc.reverse ++ as.takeWhile p, as.dropWhile p) := by
  induction as generalizing acc with
  | nil => simp [List.span.loop]
  | cons a as ih =>
    rw [List.span.loop]
    split
    · next hp =>
      rw [ih (a :: acc)]
      simp [List.takeWhile_cons_of_pos hp, List.dropWhile_cons_of_pos hp,
        List.reverse_cons, List.append_assoc]
    · next hp =>
      simp [List.takeWhile_cons_of_neg (by simpa using hp),
        List.dropWhile_cons_of_neg (by simpa using hp)]

private theorem span_eq (p : Char → Bool) (as : List Char) :
    as.span p = (as.takeWhile p, as.dropWhile p) := by
  simp [List.span, span_loop_eq p as []]

private theorem name_of_eq (s : String) (n : HeaderName) (h : HeaderName.of? s = some n) :
    n.value = s := by
  simp only [HeaderName.of?] at h
  split at h
  · cases h
    rfl
  · cases h

private theorem value_of_eq (s : String) (v : FieldValue) (h : FieldValue.of? s = some v) :
    v.value = s := by
  simp only [FieldValue.of?] at h
  split at h
  · cases h
    rfl
  · cases h

private theorem wsp_byte (c : Char) (h : isWsp c = true) : c.toUInt8 = 32 ∨ c.toUInt8 = 9 := by
  simp only [isWsp, Bool.or_eq_true] at h
  cases h with
  | inl h =>
    have hc : c = ' ' := beq_iff_eq.mp (by simpa using h)
    subst hc
    exact Or.inl (by decide)
  | inr h =>
    have hc : c = '\t' := beq_iff_eq.mp (by simpa using h)
    subst hc
    exact Or.inr (by decide)

private theorem trimOws_parts (cs : List Char) :
    ∃ pre core post,
      cs = pre ++ core ++ post ∧
      (∀ c ∈ pre, isWsp c = true) ∧
      (∀ c ∈ post, isWsp c = true) ∧
      trimOws cs = core := by
  let pre := cs.takeWhile isWsp
  let mid := cs.dropWhile isWsp
  have hpre : pre ++ mid = cs := by simp [pre, mid]
  let core := (mid.reverse.dropWhile isWsp).reverse
  let post := (mid.reverse.takeWhile isWsp).reverse
  have hrev : mid.reverse = mid.reverse.takeWhile isWsp ++ mid.reverse.dropWhile isWsp :=
    (List.takeWhile_append_dropWhile (p := isWsp) (l := mid.reverse)).symm
  have hmid : mid = core ++ post := by
    have hflip := congrArg List.reverse hrev
    rw [List.reverse_reverse, List.reverse_append] at hflip
    simpa [core, post, List.reverse_reverse] using hflip
  refine ⟨pre, core, post, ?_, ?_, ?_, ?_⟩
  · rw [← hpre, hmid, List.append_assoc]
  · intro c hc
    have hall := List.all_takeWhile (p := isWsp) (l := cs)
    exact (List.all_eq_true.mp hall) c hc
  · intro c hc
    have hall := List.all_takeWhile (p := isWsp) (l := mid.reverse)
    have hc' : c ∈ mid.reverse.takeWhile isWsp := by simpa [post, List.mem_reverse] using hc
    exact (List.all_eq_true.mp hall) c hc'
  · simp [trimOws, core, mid]

private theorem colon_byte : ':'.toUInt8 = 58 := by decide

private theorem parseField_line (s : String) (f : Field) (h : parseField s = .ok f) :
    FieldLine f (asciiOf s) := by
  unfold parseField at h
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c0 cs0 =>
    simp only [hs] at h
    cases hw : isWsp c0 with
    | true => simp [hw] at h
    | false =>
      simp only [hw] at h
      rw [span_eq (· != ':') (c0 :: cs0)] at h
      have hdrop : (c0 :: cs0).dropWhile (· != ':') = s.toList.dropWhile (· != ':') := by
        simp [hs]
      have htake : (c0 :: cs0).takeWhile (· != ':') = s.toList.takeWhile (· != ':') := by
        simp [hs]
      rw [hdrop, htake] at h
      cases hr : s.toList.dropWhile (· != ':') with
      | nil => simp [hr] at h
      | cons col value =>
        simp only [hr] at h
        have hcol : col = ':' := by
          have hhead := List.head_dropWhile_not (· != ':')
            (l := s.toList) (w := by simp [hr])
          have hfalse : (col != ':') = false := by simpa [hr] using hhead
          exact bne_false_eq hfalse
        simp only [hcol] at h
        cases hn : HeaderName.of? (String.ofList (s.toList.takeWhile (· != ':'))) with
        | none => simp [hn] at h
        | some n =>
          cases hv : FieldValue.of? (String.ofList (trimOws value)) with
          | none => simp [hn, hv] at h
          | some v =>
            simp only [hn, hv] at h
            injection h with hf
            obtain ⟨pre, core, post, hval, hpre, hpost, htrim⟩ := trimOws_parts value
            have hname : n.value = String.ofList (s.toList.takeWhile (· != ':')) :=
              name_of_eq _ n hn
            have hvalue : v.value = String.ofList (trimOws value) := value_of_eq _ v hv
            have htake : s.toList =
                s.toList.takeWhile (· != ':') ++ ':' :: value := by
              simpa [hr, hcol] using
                (List.takeWhile_append_dropWhile (p := (· != ':')) (l := s.toList)).symm
            refine ⟨pre.map (·.toUInt8), post.map (·.toUInt8), ?_, ?_, ?_⟩
            · intro b hb
              obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hb
              exact wsp_byte ch (hpre ch hch)
            · intro b hb
              obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hb
              exact wsp_byte ch (hpost ch hch)
            · have hfdef : f = { name := n, value := v } := hf.symm
              have hnameB : asciiOf f.name.value =
                  (s.toList.takeWhile (· != ':')).map (·.toUInt8) := by
                rw [hfdef]
                simp [hname, asciiOf_ofList]
              have hvalueB : asciiOf f.value.value = core.map (·.toUInt8) := by
                rw [hfdef]
                simp [hvalue, htrim, asciiOf_ofList]
              have hline : asciiOf s =
                  (s.toList.takeWhile (· != ':')).map (·.toUInt8) ++
                    ':'.toUInt8 :: value.map (·.toUInt8) := by
                rw [show asciiOf s = s.toList.map (·.toUInt8) by simp [asciiOf]]
                rw [congrArg (List.map (·.toUInt8)) htake]
                simp [List.map_append, List.map_cons]
              have hvalB : value.map (·.toUInt8) =
                  pre.map (·.toUInt8) ++ core.map (·.toUInt8) ++ post.map (·.toUInt8) := by
                rw [hval]
                simp [List.map_append]
              rw [hline, hvalB, colon_byte, ← hnameB, ← hvalueB]
              simp [List.append_assoc, List.cons_append]

private theorem hex_isNone_of_not_some (c : Char) (h : (hexDigit? c).isSome = false) :
    (hexDigit? c).isNone = true := by
  cases hhex : hexDigit? c with
  | none => rfl
  | some d => simp [hhex] at h

private theorem parseChunkSize_eq (s : String) :
    parseChunkSize s =
      match hexValue? (s.toList.takeWhile (fun c => (hexDigit? c).isSome)) with
      | none => .error "bad chunk size"
      | some n =>
        if chunkExtOk (s.toList.dropWhile (fun c => (hexDigit? c).isSome)) then .ok n
        else .error "bad chunk extension" := by
  unfold parseChunkSize
  simp only [span_eq]

private theorem parseChunkSize_parts (s : String) (n : Nat) (h : parseChunkSize s = .ok n) :
    ∃ hex ext,
      s.toList = hex ++ ext ∧
      hex ≠ [] ∧
      (∀ c ∈ hex, (hexDigit? c).isSome = true) ∧
      hexValue? hex = some n ∧
      chunkExtOk ext = true ∧
      match ext with
      | [] => True
      | c :: _ => (hexDigit? c).isNone = true := by
  unfold parseChunkSize at h
  simp only [span_eq] at h
  let hex := s.toList.takeWhile (fun c => (hexDigit? c).isSome)
  let ext := s.toList.dropWhile (fun c => (hexDigit? c).isSome)
  have hhex : hexValue? hex = some n := by
    cases hv : hexValue? hex with
    | none => simp [hex, hv] at h
    | some n' =>
      cases he : chunkExtOk ext with
      | false => simp [hex, ext, hv, he] at h
      | true =>
        simp [hex, ext, hv, he] at h
        exact congrArg some h
  have hext : chunkExtOk ext = true := by
    cases hv : hexValue? hex with
    | none => simp [hex, hv] at h
    | some n' =>
      cases he : chunkExtOk ext with
      | false => simp [hex, ext, hv, he] at h
      | true => rfl
  have hall : ∀ c ∈ hex, (hexDigit? c).isSome = true := by
    intro c hc
    exact (List.all_eq_true.mp (List.all_takeWhile (p := fun c => (hexDigit? c).isSome) (l := s.toList))) c hc
  have hne : hex ≠ [] := by
    intro hempty
    simp [hempty, hexValue?] at hhex
  have hsplit : s.toList = hex ++ ext := by simp [hex, ext]
  refine ⟨hex, ext, hsplit, hne, hall, hhex, hext, ?_⟩
  cases hextList : ext with
  | nil => trivial
  | cons c cs =>
    have w : ext ≠ [] := by simp [hextList]
    have hnot := List.head_dropWhile_not (fun c => (hexDigit? c).isSome)
      (l := s.toList) (w := by simpa [ext] using w)
    exact hex_isNone_of_not_some c (by simpa [ext, hextList] using hnot)

private theorem go_cl0 (msg : Msg) (b : UInt8) (bs : List UInt8) :
    go (.clBody msg 0) (b :: bs) = finish msg := by
  rw [go.eq_8]

private theorem go_cl_succ (msg : Msg) (n : Nat) (b : UInt8) (bs : List UInt8) :
    go (.clBody msg (n + 1)) (b :: bs) =
      (let msg := { msg with body := b :: msg.body }
       if n = 0 then finish msg else go (.clBody msg n) bs) := by
  rw [go.eq_9]

private theorem of_finish (msg : Msg) (req : Request) (h : finish msg = .done req) :
    req = {
      method := msg.method
      target := msg.target
      headers := msg.headers
      body := msg.body.reverse.toByteArray
    } := by
  unfold finish at h
  injection h with hr
  exact hr.symm

private theorem lineOf_decode (acc : List UInt8) (s : String) (h : lineOf acc = .ok s) :
    decodeAscii acc.reverse = some s := by
  unfold lineOf uint8sToString? at h
  cases hdec : decodeAscii acc.reverse with
  | none => simp [hdec] at h
  | some s' =>
    simp [hdec] at h
    exact congrArg some h

private theorem isEmpty_eq (acc : List UInt8) : acc.isEmpty = true ↔ acc = [] := by
  cases acc <;> simp

private theorem bodyPlan_empty {hs : List Field} (h : bodyPlan hs = .ok .empty) :
    lengthPlan hs = .ok .empty := by
  simp only [bodyPlan] at h
  cases hp : lengthPlan hs with
  | error e => simp [hp] at h
  | ok p =>
    cases p with
    | empty => rfl
    | fixed n => simp [hp] at h
    | chunked => simp [hp] at h

private theorem bodyPlan_fixed {hs : List Field} {n : Nat} (h : bodyPlan hs = .ok (.fixed n)) :
    lengthPlan hs = .ok (.fixed n) := by
  simp only [bodyPlan] at h
  cases hp : lengthPlan hs with
  | error e => simp [hp] at h
  | ok p =>
    cases p with
    | empty => simp [hp] at h
    | chunked => simp [hp] at h
    | fixed m =>
      simp [hp] at h
      cases h
      rfl

private theorem bodyPlan_chunked {hs : List Field} (h : bodyPlan hs = .ok .chunked) :
    lengthPlan hs = .ok .chunked := by
  simp only [bodyPlan] at h
  cases hp : lengthPlan hs with
  | error e => simp [hp] at h
  | ok p =>
    cases p with
    | empty => simp [hp] at h
    | fixed n => simp [hp] at h
    | chunked => rfl

private theorem requestGrammar_crlf (wire : List UInt8) (req : Request)
    (h : requestGrammar wire req) : requestGrammar (crlf ++ wire) req := by
  obtain ⟨lead, line, headers, body, main, ts, dec, hw, hlead, hline, hh, hb, hhs, hbody⟩ := h
  refine ⟨13 :: 10 :: lead, line, headers, body, main, ts, dec, ?_, Leading.crlf lead hlead,
    hline, hh, hb, hhs, hbody⟩
  rw [hw]
  simp [crlf, Web.Http.bCR, Web.Http.bLF, List.append_assoc]

private theorem hexOf_chars (hex : List Char) (n : Nat) (hne : hex ≠ [])
    (hall : ∀ c ∈ hex, (hexDigit? c).isSome = true) (hv : hexValue? hex = some n)
    (hascii : ∀ c ∈ hex, c.toNat ≤ 127) : hexOf (hex.map (·.toUInt8)) n := by
  have hdec := decode_asciiOf (String.ofList hex) (by
    intro c hc
    rw [String.toList_ofList] at hc
    exact hascii c hc)
  rw [asciiOf_ofList] at hdec
  refine ⟨String.ofList hex, hdec, ?_, ?_, ?_⟩
  · simp [String.toList_ofList, hne]
  · intro c hc
    rw [String.toList_ofList] at hc
    exact hall c hc
  · simpa [String.toList_ofList] using hv

private theorem extOf_chars (ext : List Char)
    (hfirst : match ext with | [] => True | c :: _ => (hexDigit? c).isNone = true)
    (he : chunkExtOk ext = true)
    (hascii : ∀ c ∈ ext, c.toNat ≤ 127) : extOf (ext.map (·.toUInt8)) := by
  have hdec := decode_asciiOf (String.ofList ext) (by
    intro c hc
    rw [String.toList_ofList] at hc
    exact hascii c hc)
  rw [asciiOf_ofList] at hdec
  refine ⟨String.ofList ext, hdec, ?_, ?_⟩
  · simpa [String.toList_ofList] using he
  · cases ext with
    | nil => simp
    | cons c cs =>
      simp at hfirst ⊢
      exact hfirst

private theorem chunkLine_bytes (acc : List UInt8) (s : String) (n : Nat)
    (hl : lineOf acc = .ok s) (hp : parseChunkSize s = .ok n) :
    ∃ hex ext, acc.reverse = hex ++ ext ∧ hexOf hex n ∧ extOf ext := by
  have hdec := lineOf_decode acc s hl
  have hbytes := asciiOf_decode _ _ hdec
  obtain ⟨hexC, extC, hsplit, hne, hall, hval, hext, hfirst⟩ := parseChunkSize_parts s n hp
  have hle := decodeAscii_le _ _ hdec
  have hhexLe : ∀ c ∈ hexC, c.toNat ≤ 127 := fun c hc =>
    hle c (by simpa [hsplit, List.mem_append] using Or.inl hc)
  have hextLe : ∀ c ∈ extC, c.toNat ≤ 127 := fun c hc =>
    hle c (by simpa [hsplit, List.mem_append] using Or.inr hc)
  refine ⟨hexC.map (·.toUInt8), extC.map (·.toUInt8), ?_, ?_, ?_⟩
  · rw [hbytes, asciiOf, hsplit, List.map_append]
  · exact hexOf_chars hexC n hne hall hval hhexLe
  · exact extOf_chars extC hfirst hext hextLe

/-- Header block and body still to come, given fields and decoded bytes already stored in `msg`. -/
private def headersClosed (msg : Msg) (suf : List UInt8) (req : Request) : Prop :=
  ∃ headers body main ts dec,
    suf = headers ++ crlf ++ body ∧
    HeaderBytes main headers ∧
    BodyBytes (msg.headers ++ main) body dec ts ∧
    req = {
      method := msg.method
      target := msg.target
      headers := msg.headers ++ main ++ ts
      body := (msg.body.reverse ++ dec).toByteArray
    }

/-- Trailer block, including the blank line that ends it. -/
private def trailerClosed (msg : Msg) (suf : List UInt8) (req : Request) : Prop :=
  ∃ lines ts,
    suf = lines ++ crlf ∧
    HeaderBytes ts lines ∧
    (∀ f ∈ ts, forbiddenTrailerName f.name = false) ∧
    req = {
      method := msg.method
      target := msg.target
      headers := msg.headers ++ ts
      body := msg.body.reverse.toByteArray
    }

private theorem headersClosed_field (msg : Msg) (line : List UInt8) (f : Field)
    (rest : List UInt8) (req : Request) (hf : FieldLine f line)
    (h : headersClosed { msg with headers := msg.headers ++ [f] } rest req) :
    headersClosed msg (line ++ crlf ++ rest) req := by
  obtain ⟨headers, body, main, ts, dec, hsuf, hhead, hbody, hreq⟩ := h
  refine ⟨line ++ crlf ++ headers, body, f :: main, ts, dec, ?_, ?_, ?_, ?_⟩
  · rw [hsuf]; simp [List.append_assoc]
  · exact HeaderBytes.cons f main line headers hf hhead
  · simpa [List.append_assoc] using hbody
  · rw [hreq]; simp [List.append_assoc]

private theorem trailerClosed_field (msg : Msg) (line : List UInt8) (f : Field)
    (rest : List UInt8) (req : Request) (hf : FieldLine f line)
    (hforb : forbiddenTrailerName f.name = false)
    (h : trailerClosed { msg with headers := msg.headers ++ [f] } rest req) :
    trailerClosed msg (line ++ crlf ++ rest) req := by
  obtain ⟨lines, ts, hsuf, hhead, hsafe, hreq⟩ := h
  refine ⟨line ++ crlf ++ lines, f :: ts, ?_, ?_, ?_, ?_⟩
  · rw [hsuf]; simp [List.append_assoc]
  · exact HeaderBytes.cons f ts line lines hf hhead
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hforb
    · exact hsafe g hg
  · rw [hreq]; simp [List.append_assoc]

private theorem trailerClosed_blank (msg : Msg) (req : Request) (h : finish msg = .done req) :
    trailerClosed msg crlf req := by
  refine ⟨[], [], rfl, HeaderBytes.nil, ?_, ?_⟩
  · intro f hf
    cases hf
  · simpa [List.append_nil] using of_finish msg req h

private theorem requestGrammar_closed (method : Method) (target : Target) (line suf : List UInt8)
    (req : Request)
    (hline : line = asciiOf (method.toString ++ " " ++ target.toString ++ " " ++ version))
    (h : headersClosed { method, target, headers := [], body := [] } suf req) :
    requestGrammar (line ++ crlf ++ suf) req := by
  obtain ⟨headers, body, main, ts, dec, hsuf, hh, hb, hreq⟩ := h
  rw [hreq]
  refine ⟨[], line, headers, body, main, ts, dec, ?_, Leading.nil, hline, hh, hb, ?_, ?_⟩
  · rw [hsuf]; simp [List.append_assoc]
  · simp
  · simp

/-- What a `done` result from this phase has consumed. The suffix is a prefix of the buffer. -/
private def PhaseDone : Phase → List UInt8 → Request → Prop
  | .start, bytes, req =>
      ∃ wire rest, bytes = wire ++ rest ∧ requestGrammar wire req
  | .startCR, bytes, req =>
      ∃ wire rest, bytes = wire ++ rest ∧ requestGrammar (bCR :: wire) req
  | .req acc, bytes, req =>
      ∃ wire rest, bytes = wire ++ rest ∧ requestGrammar (acc.reverse ++ wire) req
  | .reqCR acc, bytes, req =>
      ∃ wire rest, bytes = wire ++ rest ∧ requestGrammar (acc.reverse ++ bCR :: wire) req
  | .hdr msg acc, bytes, req =>
      ∃ wire rest, bytes = wire ++ rest ∧ headersClosed msg (acc.reverse ++ wire) req
  | .hdrCR msg acc, bytes, req =>
      ∃ wire rest, bytes = wire ++ rest ∧ headersClosed msg (acc.reverse ++ bCR :: wire) req
  | .clBody msg left, bytes, req =>
      ∃ data rest, bytes = data ++ rest ∧ data.length = left ∧
        req = {
          method := msg.method
          target := msg.target
          headers := msg.headers
          body := (msg.body.reverse ++ data).toByteArray
        }
  | .chunkSize msg acc, bytes, req =>
      ∃ wire rest dec ts, bytes = wire ++ rest ∧
        ChunkBytes (acc.reverse ++ wire) dec ts ∧
        (∀ f ∈ ts, forbiddenTrailerName f.name = false) ∧
        req = {
          method := msg.method
          target := msg.target
          headers := msg.headers ++ ts
          body := (msg.body.reverse ++ dec).toByteArray
        }
  | .chunkSizeCR msg acc, bytes, req =>
      ∃ wire rest dec ts, bytes = wire ++ rest ∧
        ChunkBytes (acc.reverse ++ bCR :: wire) dec ts ∧
        (∀ f ∈ ts, forbiddenTrailerName f.name = false) ∧
        req = {
          method := msg.method
          target := msg.target
          headers := msg.headers ++ ts
          body := (msg.body.reverse ++ dec).toByteArray
        }
  | .chunkData msg left, bytes, req =>
      ∃ data restWire rest dec ts,
        bytes = data ++ crlf ++ restWire ++ rest ∧
        data.length = left ∧
        ChunkBytes restWire dec ts ∧
        (∀ f ∈ ts, forbiddenTrailerName f.name = false) ∧
        req = {
          method := msg.method
          target := msg.target
          headers := msg.headers ++ ts
          body := (msg.body.reverse ++ data ++ dec).toByteArray
        }
  | .chunkCR1 msg, bytes, req =>
      ∃ restWire rest dec ts,
        bytes = crlf ++ restWire ++ rest ∧
        ChunkBytes restWire dec ts ∧
        (∀ f ∈ ts, forbiddenTrailerName f.name = false) ∧
        req = {
          method := msg.method
          target := msg.target
          headers := msg.headers ++ ts
          body := (msg.body.reverse ++ dec).toByteArray
        }
  | .chunkLF msg, bytes, req =>
      ∃ restWire rest dec ts,
        bytes = (bLF :: restWire) ++ rest ∧
        ChunkBytes restWire dec ts ∧
        (∀ f ∈ ts, forbiddenTrailerName f.name = false) ∧
        req = {
          method := msg.method
          target := msg.target
          headers := msg.headers ++ ts
          body := (msg.body.reverse ++ dec).toByteArray
        }
  | .trailer msg acc, bytes, req =>
      ∃ wire rest, bytes = wire ++ rest ∧ trailerClosed msg (acc.reverse ++ wire) req
  | .trailerCR msg acc, bytes, req =>
      ∃ wire rest, bytes = wire ++ rest ∧ trailerClosed msg (acc.reverse ++ bCR :: wire) req

private theorem blf_ne_bcr : bLF ≠ bCR := by decide

private theorem cons_wire (b : UInt8) {bs wire rest : List UInt8}
    (h : bs = wire ++ rest) : b :: bs = (b :: wire) ++ rest := by
  rw [h]
  exact List.cons_append.symm

private theorem go_completes (phase : Phase) (bytes : List UInt8) (req : Request)
    (h : go phase bytes = .done req) : PhaseDone phase bytes req := by
  induction bytes generalizing phase req with
  | nil =>
    rw [go.eq_1] at h
    cases h
  | cons b bs ih =>
    cases phase with
    | start =>
      rw [go.eq_2] at h
      by_cases hcr : b = bCR
      · simp [hcr] at h
        rcases ih .startCR req h with ⟨wire, rest, hsplit, hg⟩
        exact ⟨b :: wire, rest, cons_wire b hsplit, by simpa [hcr] using hg⟩
      · by_cases hlf : b = bLF
        · simp [hlf, blf_ne_bcr] at h
        · simp [hcr, hlf] at h
          rcases ih (.req [b]) req h with ⟨wire, rest, hsplit, hg⟩
          refine ⟨b :: wire, rest, cons_wire b hsplit, ?_⟩
          simpa using hg
    | startCR =>
      rw [go.eq_3] at h
      by_cases hlf : b = bLF
      · simp [hlf] at h
        rcases ih .start req h with ⟨wire, rest, hsplit, hg⟩
        refine ⟨bLF :: wire, rest, by simpa [hlf] using cons_wire b hsplit, ?_⟩
        simpa [crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF, List.append_assoc] using
          requestGrammar_crlf wire req hg
      · simp [hlf] at h
    | req acc =>
      rw [go.eq_4] at h
      by_cases hcr : b = bCR
      · simp [hcr] at h
        rcases ih (.reqCR acc) req h with ⟨wire, rest, hsplit, hg⟩
        exact ⟨b :: wire, rest, cons_wire b hsplit, by simpa [hcr] using hg⟩
      · by_cases hlf : b = bLF
        · simp [hlf, blf_ne_bcr] at h
        · simp [hcr, hlf] at h
          rcases ih (.req (b :: acc)) req h with ⟨wire, rest, hsplit, hg⟩
          refine ⟨b :: wire, rest, cons_wire b hsplit, ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using hg
    | reqCR acc =>
      rw [go.eq_5] at h
      by_cases hlf : b = bLF
      · simp [hlf] at h
        cases hline : lineOf acc with
        | error e => simp [hline] at h
        | ok s =>
          simp [hline] at h
          cases hpr : parseRequestLine s with
          | error e => simp [hpr] at h
          | ok p =>
            rcases p with ⟨method, target⟩
            simp [hpr] at h
            rcases ih (.hdr { method, target, headers := [], body := [] } []) req h with
              ⟨wire, rest, hsplit, hc⟩
            refine ⟨bLF :: wire, rest, by simpa [hlf] using cons_wire b hsplit, ?_⟩
            have hdec := lineOf_decode acc s hline
            have hbytes := asciiOf_decode _ _ hdec
            have hstr := parseRequestLine_spec s method target hpr
            have hlineb : acc.reverse = asciiOf
                (method.toString ++ " " ++ target.toString ++ " " ++ version) := by
              rw [hbytes, hstr]
            have hg := requestGrammar_closed method target acc.reverse wire req hlineb hc
            simpa [hlf, List.append_assoc, crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF] using hg
      · simp [hlf] at h
    | hdr msg acc =>
      rw [go.eq_6] at h
      by_cases hcr : b = bCR
      · simp [hcr] at h
        rcases ih (.hdrCR msg acc) req h with ⟨wire, rest, hsplit, hc⟩
        exact ⟨b :: wire, rest, cons_wire b hsplit, by simpa [hcr] using hc⟩
      · by_cases hlf : b = bLF
        · simp [hlf, blf_ne_bcr] at h
        · simp [hcr, hlf] at h
          rcases ih (.hdr msg (b :: acc)) req h with ⟨wire, rest, hsplit, hc⟩
          refine ⟨b :: wire, rest, cons_wire b hsplit, ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using hc
    | hdrCR msg acc =>
      rw [go.eq_7] at h
      by_cases hlf : b = bLF
      · simp [hlf] at h
        by_cases hempty : acc = []
        · simp [hempty] at h
          subst hempty
          cases hp : bodyPlan msg.headers with
          | error e => simp [hp] at h
          | ok plan =>
            cases plan with
            | empty =>
              simp [hp] at h
              have hlen := bodyPlan_empty hp
              have hr := of_finish msg req h
              refine ⟨[bLF], bs, by simp [hlf], ?_⟩
              refine ⟨[], [], [], [], [], rfl, HeaderBytes.nil, ?_, ?_⟩
              · simpa using BodyBytes.empty msg.headers hlen
              · rw [hr]; simp
            | chunked =>
              simp [hp] at h
              have hlen := bodyPlan_chunked hp
              rcases ih (.chunkSize msg []) req h with ⟨wire, rest, dec, ts, hsplit, hchunk, hsafe, hreq⟩
              refine ⟨bLF :: wire, rest, by simpa [hlf] using cons_wire b hsplit, ?_⟩
              refine ⟨[], wire, [], ts, dec,
                by simp [crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF], HeaderBytes.nil, ?_, ?_⟩
              · simpa using BodyBytes.chunked msg.headers wire dec ts hlen hchunk hsafe
              · rw [hreq]; simp
            | fixed n =>
              simp [hp] at h
              have hlen := bodyPlan_fixed hp
              rcases ih (.clBody msg n) req h with ⟨data, rest, hsplit, hdata, hreq⟩
              refine ⟨bLF :: data, rest, by simpa [hlf] using cons_wire b hsplit, ?_⟩
              refine ⟨[], data, [], [], data,
                by simp [crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF], HeaderBytes.nil, ?_, ?_⟩
              · simpa using BodyBytes.fixed msg.headers n data hlen hdata
              · rw [hreq]; simp
        · simp [hempty] at h
          cases hline : lineOf acc with
          | error e => simp [hline] at h
          | ok s =>
            simp [hline] at h
            cases hf : parseField s with
            | error e => simp [hf] at h
            | ok f =>
              simp [hf] at h
              have hdec := lineOf_decode acc s hline
              have hbytes := asciiOf_decode _ _ hdec
              have hfield := parseField_line s f hf
              have hfield' : FieldLine f acc.reverse := by simpa [hbytes] using hfield
              rcases ih (.hdr { msg with headers := msg.headers ++ [f] } []) req h with
                ⟨wire, rest, hsplit, hc⟩
              refine ⟨bLF :: wire, rest, by simpa [hlf] using cons_wire b hsplit, ?_⟩
              have hc' := headersClosed_field msg acc.reverse f wire req hfield' hc
              simpa [hlf, List.append_assoc, crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF] using hc'
      · simp [hlf] at h
    | clBody msg left =>
      cases left with
      | zero =>
        rw [go.eq_8] at h
        refine ⟨[], b :: bs, rfl, rfl, ?_⟩
        simpa [List.append_nil] using of_finish msg req h
      | succ n =>
        rw [go.eq_9] at h
        by_cases hn : n = 0
        · simp [hn] at h
          have hr := of_finish { msg with body := b :: msg.body } req h
          refine ⟨[b], bs, rfl, by simp [hn], ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using hr
        · simp [hn] at h
          rcases ih (.clBody { msg with body := b :: msg.body } n) req h with
            ⟨data, rest, hsplit, hdata, hreq⟩
          refine ⟨b :: data, rest, cons_wire b hsplit, by simp [hdata], ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using hreq
    | chunkSize msg acc =>
      rw [go.eq_10] at h
      by_cases hcr : b = bCR
      · simp [hcr] at h
        rcases ih (.chunkSizeCR msg acc) req h with ⟨wire, rest, dec, ts, hsplit, hchunk, hsafe, hreq⟩
        exact ⟨b :: wire, rest, dec, ts, cons_wire b hsplit, by simpa [hcr] using hchunk, hsafe, hreq⟩
      · by_cases hlf : b = bLF
        · simp [hlf, blf_ne_bcr] at h
        · simp [hcr, hlf] at h
          rcases ih (.chunkSize msg (b :: acc)) req h with
            ⟨wire, rest, dec, ts, hsplit, hchunk, hsafe, hreq⟩
          refine ⟨b :: wire, rest, dec, ts, cons_wire b hsplit, ?_, hsafe, hreq⟩
          simpa [List.reverse_cons, List.append_assoc] using hchunk
    | chunkSizeCR msg acc =>
      rw [go.eq_11] at h
      by_cases hlf : b = bLF
      · simp [hlf] at h
        cases hline : lineOf acc with
        | error e => simp [hline] at h
        | ok s =>
          simp [hline] at h
          cases hp : parseChunkSize s with
          | error e => simp [hp] at h
          | ok n =>
            cases n with
            | zero =>
              simp [hp] at h
              obtain ⟨hex, ext, hsplitHex, hhex, hext⟩ := chunkLine_bytes acc s 0 hline hp
              rcases ih (.trailer msg []) req h with ⟨wire, rest, hwire, htrail⟩
              obtain ⟨lines, ts, hsuf, hhead, hsafe, hreq⟩ := htrail
              refine ⟨bLF :: wire, rest, [], ts, by simpa [hlf] using cons_wire b hwire, ?_, hsafe, ?_⟩
              · have hchunk := ChunkBytes.last hex ext lines ts hhex hext hhead
                have hsuf' : wire = lines ++ crlf := by
                  simpa [List.reverse_nil, List.nil_append] using hsuf
                have hwireb : acc.reverse ++ bCR :: bLF :: wire =
                    hex ++ ext ++ crlf ++ lines ++ crlf := by
                  rw [hsplitHex, hsuf']
                  simp [crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF, List.append_assoc]
                exact hwireb.symm ▸ hchunk
              · simpa [List.append_nil] using hreq
            | succ k =>
              simp [hp] at h
              obtain ⟨hex, ext, hsplitHex, hhex, hext⟩ := chunkLine_bytes acc s (k + 1) hline hp
              rcases ih (.chunkData msg (k + 1)) req h with
                ⟨data, restWire, rest, dec, ts, hwire, hdata, hchunk, hsafe, hreq⟩
              refine ⟨b :: ((data ++ crlf) ++ restWire), rest, data ++ dec, ts, ?_, ?_, hsafe, ?_⟩
              · rw [hlf, hwire]
                simp [List.cons_append, List.append_assoc]
              · have hmore :=
                  ChunkBytes.more (n := k + 1) (hex := hex) (ext := ext) (data := data)
                    (rest := restWire) (dec := dec) (restDec := dec) (ts := ts)
                    (hn := Nat.succ_ne_zero k) (hh := hhex) (he := hext)
                    (hlen := hdata) (hr := hchunk)
                rw [hlf]
                have hidx :
                    acc.reverse ++ bCR :: bLF :: ((data ++ crlf) ++ restWire) =
                      hex ++ ext ++ crlf ++ data ++ crlf ++ restWire := by
                  rw [hsplitHex]
                  simp [crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF, List.append_assoc]
                exact hidx.symm ▸ hmore
              · simpa [List.append_assoc] using hreq
      · simp [hlf] at h
    | chunkData msg left =>
      cases left with
      | zero =>
        rw [go.eq_12] at h
        cases h
      | succ n =>
        rw [go.eq_13] at h
        by_cases hn : n = 0
        · simp [hn] at h
          rcases ih (.chunkCR1 { msg with body := b :: msg.body }) req h with
            ⟨restWire, rest, dec, ts, hwire, hchunk, hsafe, hreq⟩
          refine ⟨[b], restWire, rest, dec, ts, ?_, by simp [hn], hchunk, hsafe, ?_⟩
          · simpa [List.append_assoc] using hwire
          · simpa [List.reverse_cons, List.append_assoc] using hreq
        · simp [hn] at h
          rcases ih (.chunkData { msg with body := b :: msg.body } n) req h with
            ⟨data, restWire, rest, dec, ts, hwire, hdata, hchunk, hsafe, hreq⟩
          refine ⟨b :: data, restWire, rest, dec, ts, ?_, by simp [hdata], hchunk, hsafe, ?_⟩
          · simpa [List.append_assoc] using hwire
          · simpa [List.reverse_cons, List.append_assoc] using hreq
    | chunkCR1 msg =>
      rw [go.eq_14] at h
      by_cases hcr : b = bCR
      · simp [hcr] at h
        rcases ih (.chunkLF msg) req h with ⟨restWire, rest, dec, ts, hwire, hchunk, hsafe, hreq⟩
        refine ⟨restWire, rest, dec, ts, ?_, hchunk, hsafe, hreq⟩
        rw [hcr, hwire]
        simp [List.cons_append, crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF]
      · by_cases hlf : b = bLF
        · simp [hlf, blf_ne_bcr] at h
        · simp [hcr, hlf] at h
    | chunkLF msg =>
      rw [go.eq_15] at h
      by_cases hlf : b = bLF
      · simp [hlf] at h
        rcases ih (.chunkSize msg []) req h with ⟨restWire, rest, dec, ts, hwire, hchunk, hsafe, hreq⟩
        refine ⟨restWire, rest, dec, ts, ?_, ?_, hsafe, hreq⟩
        · rw [hlf, hwire]
          simp [List.cons_append]
        · simpa [List.reverse_nil, List.nil_append] using hchunk
      · simp [hlf] at h
    | trailer msg acc =>
      rw [go.eq_16] at h
      by_cases hcr : b = bCR
      · simp [hcr] at h
        rcases ih (.trailerCR msg acc) req h with ⟨wire, rest, hsplit, hc⟩
        exact ⟨b :: wire, rest, cons_wire b hsplit, by simpa [hcr] using hc⟩
      · by_cases hlf : b = bLF
        · simp [hlf, blf_ne_bcr] at h
        · simp [hcr, hlf] at h
          rcases ih (.trailer msg (b :: acc)) req h with ⟨wire, rest, hsplit, hc⟩
          refine ⟨b :: wire, rest, cons_wire b hsplit, ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using hc
    | trailerCR msg acc =>
      rw [go.eq_17] at h
      by_cases hlf : b = bLF
      · simp [hlf] at h
        by_cases hempty : acc = []
        · simp [hempty] at h
          subst hempty
          refine ⟨[bLF], bs, by simp [hlf], ?_⟩
          simpa [crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF] using trailerClosed_blank msg req h
        · simp [hempty] at h
          cases hline : lineOf acc with
          | error e => simp [hline] at h
          | ok s =>
            simp [hline] at h
            cases hf : parseField s with
            | error e => simp [hf] at h
            | ok f =>
              simp [hf] at h
              cases hforb : forbiddenTrailerName f.name with
              | true => simp [hforb] at h
              | false =>
                simp [hforb] at h
                have hdec := lineOf_decode acc s hline
                have hbytes := asciiOf_decode _ _ hdec
                have hfield := parseField_line s f hf
                have hfield' : FieldLine f acc.reverse := by simpa [hbytes] using hfield
                rcases ih (.trailer { msg with headers := msg.headers ++ [f] } []) req h with
                  ⟨wire, rest, hsplit, hc⟩
                refine ⟨bLF :: wire, rest, by simpa [hlf] using cons_wire b hsplit, ?_⟩
                have hc' := trailerClosed_field msg acc.reverse f wire req hfield' hforb hc
                simpa [hlf, List.append_assoc, crlf, bCR, bLF, Web.Http.bCR, Web.Http.bLF] using hc'
      · simp [hlf] at h

private theorem prefix_const {phase : Phase} {b : UInt8} {bs post : List UInt8}
    (hstep : ∀ xs ys, go phase (b :: xs) = go phase (b :: ys)) :
    go phase (b :: bs) = .needMore ∨ go phase ((b :: bs) ++ post) = go phase (b :: bs) := by
  have happ : go phase ((b :: bs) ++ post) = go phase (b :: (bs ++ post)) := rfl
  rw [happ, hstep bs (bs ++ post)]
  exact Or.inr rfl

private theorem prefix_tail {phase phase' : Phase} {b : UInt8} {bs post : List UInt8}
    (hstep : ∀ xs, go phase (b :: xs) = go phase' xs)
    (ih : go phase' bs = .needMore ∨ go phase' (bs ++ post) = go phase' bs) :
    go phase (b :: bs) = .needMore ∨ go phase ((b :: bs) ++ post) = go phase (b :: bs) := by
  have happ : go phase ((b :: bs) ++ post) = go phase (b :: (bs ++ post)) := rfl
  rw [happ, hstep bs, hstep (bs ++ post)]
  exact ih

/-- A committed `done` or `error` ignores bytes that were not read.
`needMore` means `pre` ran out before a decision. -/
private theorem go_prefix (phase : Phase) (pre post : List UInt8) :
    go phase pre = .needMore ∨ go phase (pre ++ post) = go phase pre := by
  induction pre generalizing phase with
  | nil =>
    left
    simp only [go.eq_1]
  | cons b bs ih =>
    cases phase with
    | start =>
      cases hcr : (b == bCR) with
      | true =>
        exact prefix_tail (by intro xs; simp [go.eq_2, hcr]) (ih .startCR)
      | false =>
        cases hlf : (b == bLF) with
        | true =>
          exact prefix_const (by intro xs ys; simp [go.eq_2, hcr, hlf])
        | false =>
          exact prefix_tail (by intro xs; simp [go.eq_2, hcr, hlf]) (ih (.req [b]))
    | startCR =>
      cases hlf : (b == bLF) with
      | true =>
        exact prefix_tail (by intro xs; simp [go.eq_3, hlf]) (ih .start)
      | false =>
        exact prefix_const (by intro xs ys; simp [go.eq_3, hlf])
    | req acc =>
      cases hcr : (b == bCR) with
      | true =>
        exact prefix_tail (by intro xs; simp [go.eq_4, hcr]) (ih (.reqCR acc))
      | false =>
        cases hlf : (b == bLF) with
        | true =>
          exact prefix_const (by intro xs ys; simp [go.eq_4, hcr, hlf])
        | false =>
          exact prefix_tail (by intro xs; simp [go.eq_4, hcr, hlf]) (ih (.req (b :: acc)))
    | reqCR acc =>
      cases hlf : (b == bLF) with
      | false =>
        exact prefix_const (by intro xs ys; simp [go.eq_5, hlf])
      | true =>
        cases hline : lineOf acc with
        | error e =>
          exact prefix_const (by intro xs ys; simp [go.eq_5, hlf, hline])
        | ok s =>
          cases hpr : parseRequestLine s with
          | error e =>
            exact prefix_const (by intro xs ys; simp [go.eq_5, hlf, hline, hpr])
          | ok p =>
            rcases p with ⟨method, target⟩
            exact prefix_tail (by intro xs; simp [go.eq_5, hlf, hline, hpr])
              (ih (.hdr { method, target, headers := [], body := [] } []))
    | hdr msg acc =>
      cases hcr : (b == bCR) with
      | true =>
        exact prefix_tail (by intro xs; simp [go.eq_6, hcr]) (ih (.hdrCR msg acc))
      | false =>
        cases hlf : (b == bLF) with
        | true =>
          exact prefix_const (by intro xs ys; simp [go.eq_6, hcr, hlf])
        | false =>
          exact prefix_tail (by intro xs; simp [go.eq_6, hcr, hlf]) (ih (.hdr msg (b :: acc)))
    | hdrCR msg acc =>
      cases hne : (b != bLF) with
      | true =>
        exact prefix_const (by intro xs ys; simp [go.eq_7, hne])
      | false =>
        cases hempty : acc.isEmpty with
        | true =>
          cases hp : bodyPlan msg.headers with
          | error e =>
            exact prefix_const (by intro xs ys; simp [go.eq_7, hne, hempty, hp])
          | ok plan =>
            cases plan with
            | empty =>
              exact prefix_const (by intro xs ys; simp [go.eq_7, hne, hempty, hp])
            | chunked =>
              exact prefix_tail (by intro xs; simp [go.eq_7, hne, hempty, hp])
                (ih (.chunkSize msg []))
            | fixed n =>
              exact prefix_tail (by intro xs; simp [go.eq_7, hne, hempty, hp])
                (ih (.clBody msg n))
        | false =>
          cases hline : lineOf acc with
          | error e =>
            exact prefix_const (by intro xs ys; simp [go.eq_7, hne, hempty, hline])
          | ok s =>
            cases hf : parseField s with
            | error e =>
              exact prefix_const (by intro xs ys; simp [go.eq_7, hne, hempty, hline, hf])
            | ok f =>
              exact prefix_tail (by intro xs; simp [go.eq_7, hne, hempty, hline, hf])
                (ih (.hdr { msg with headers := msg.headers ++ [f] } []))
    | clBody msg left =>
      cases left with
      | zero =>
        exact prefix_const (by intro xs ys; simp [go.eq_8])
      | succ n =>
        by_cases hn : n = 0
        · exact prefix_const (by intro xs ys; simp [go.eq_9, hn])
        · exact prefix_tail (by intro xs; simp [go.eq_9, hn])
            (ih (.clBody { msg with body := b :: msg.body } n))
    | chunkSize msg acc =>
      cases hcr : (b == bCR) with
      | true =>
        exact prefix_tail (by intro xs; simp [go.eq_10, hcr]) (ih (.chunkSizeCR msg acc))
      | false =>
        cases hlf : (b == bLF) with
        | true =>
          exact prefix_const (by intro xs ys; simp [go.eq_10, hcr, hlf])
        | false =>
          exact prefix_tail (by intro xs; simp [go.eq_10, hcr, hlf]) (ih (.chunkSize msg (b :: acc)))
    | chunkSizeCR msg acc =>
      cases hne : (b != bLF) with
      | true =>
        exact prefix_const (by intro xs ys; simp [go.eq_11, hne])
      | false =>
        cases hline : lineOf acc with
        | error e =>
          exact prefix_const (by intro xs ys; simp [go.eq_11, hne, hline])
        | ok s =>
          cases hp : parseChunkSize s with
          | error e =>
            exact prefix_const (by intro xs ys; simp [go.eq_11, hne, hline, hp])
          | ok n =>
            cases n with
            | zero =>
              exact prefix_tail (by intro xs; simp [go.eq_11, hne, hline, hp])
                (ih (.trailer msg []))
            | succ k =>
              exact prefix_tail (by intro xs; simp [go.eq_11, hne, hline, hp])
                (ih (.chunkData msg (k + 1)))
    | chunkData msg left =>
      cases left with
      | zero =>
        exact prefix_const (by intro xs ys; simp [go.eq_12])
      | succ n =>
        by_cases hn : n = 0
        · exact prefix_tail (by intro xs; simp [go.eq_13, hn])
            (ih (.chunkCR1 { msg with body := b :: msg.body }))
        · exact prefix_tail (by intro xs; simp [go.eq_13, hn])
            (ih (.chunkData { msg with body := b :: msg.body } n))
    | chunkCR1 msg =>
      cases hcr : (b == bCR) with
      | true =>
        exact prefix_tail (by intro xs; simp [go.eq_14, hcr]) (ih (.chunkLF msg))
      | false =>
        cases hlf : (b == bLF) with
        | true =>
          exact prefix_const (by intro xs ys; simp [go.eq_14, hcr, hlf])
        | false =>
          exact prefix_const (by intro xs ys; simp [go.eq_14, hcr, hlf])
    | chunkLF msg =>
      cases hlf : (b == bLF) with
      | true =>
        exact prefix_tail (by intro xs; simp [go.eq_15, hlf]) (ih (.chunkSize msg []))
      | false =>
        exact prefix_const (by intro xs ys; simp [go.eq_15, hlf])
    | trailer msg acc =>
      cases hcr : (b == bCR) with
      | true =>
        exact prefix_tail (by intro xs; simp [go.eq_16, hcr]) (ih (.trailerCR msg acc))
      | false =>
        cases hlf : (b == bLF) with
        | true =>
          exact prefix_const (by intro xs ys; simp [go.eq_16, hcr, hlf])
        | false =>
          exact prefix_tail (by intro xs; simp [go.eq_16, hcr, hlf]) (ih (.trailer msg (b :: acc)))
    | trailerCR msg acc =>
      cases hne : (b != bLF) with
      | true =>
        exact prefix_const (by intro xs ys; simp [go.eq_17, hne])
      | false =>
        cases hempty : acc.isEmpty with
        | true =>
          exact prefix_const (by intro xs ys; simp [go.eq_17, hne, hempty])
        | false =>
          cases hline : lineOf acc with
          | error e =>
            exact prefix_const (by intro xs ys; simp [go.eq_17, hne, hempty, hline])
          | ok s =>
            cases hf : parseField s with
            | error e =>
              exact prefix_const (by intro xs ys; simp [go.eq_17, hne, hempty, hline, hf])
            | ok f =>
              cases hforb : forbiddenTrailerName f.name with
              | true =>
                exact prefix_const (by intro xs ys; simp [go.eq_17, hne, hempty, hline, hf, hforb])
              | false =>
                exact prefix_tail (by intro xs; simp [go.eq_17, hne, hempty, hline, hf, hforb])
                  (ih (.trailer { msg with headers := msg.headers ++ [f] } []))

private theorem go_start_nil : go .start [] = .needMore := by
  simp [go.eq_1]

/-- Bytes walked until `go .start` leaves `needMore`. The count is from `acc`. -/
private def walk (acc : List UInt8) : List UInt8 → Nat
  | [] => acc.length
  | c :: cs =>
    match go .start (acc ++ [c]) with
    | .needMore => walk (acc ++ [c]) cs
    | .done _ => (acc ++ [c]).length
    | .error _ => (acc ++ [c]).length

/-- How many bytes `go .start` reads before it returns `done` or `error`. -/
private def decisionLength (bs : List UInt8) : Nat :=
  walk [] bs

private theorem go_start_extend {xs ys : List UInt8} {req : Request}
    (h : go .start (xs ++ ys) = .done req) :
    go .start xs = .needMore ∨ go .start xs = .done req := by
  have hp := go_prefix .start xs ys
  cases hxs : go .start xs with
  | needMore => exact Or.inl rfl
  | done req' =>
    cases hp with
    | inl hneed =>
      rw [hxs] at hneed
      cases hneed
    | inr heq =>
      rw [hxs] at heq
      rw [heq] at h
      injection h with hreq
      subst hreq
      exact Or.inr rfl
  | error _ =>
    cases hp with
    | inl hneed =>
      rw [hxs] at hneed
      cases hneed
    | inr heq =>
      rw [hxs] at heq
      rw [heq] at h
      cases h

private theorem walk_done (acc bs : List UInt8) (req : Request)
    (hacc : ∀ k, k ≤ acc.length → go .start (acc.take k) = .needMore)
    (h : go .start (acc ++ bs) = .done req) :
    go .start ((acc ++ bs).take (walk acc bs)) = .done req ∧
      (∀ k, k < walk acc bs → go .start ((acc ++ bs).take k) = .needMore) ∧
      acc.length ≤ walk acc bs ∧ walk acc bs ≤ (acc ++ bs).length := by
  induction bs generalizing acc with
  | nil =>
    simp at h
    have hnil := hacc acc.length (Nat.le_refl _)
    simp at hnil
    rw [hnil] at h
    cases h
  | cons c cs ih =>
    have hlen : (acc ++ [c]).length = acc.length + 1 := by simp [List.length_append]
    have hstep := go_start_extend (xs := acc ++ [c]) (ys := cs)
      (by simpa [List.append_assoc] using h)
    cases hstep with
    | inl hneed =>
      have hacc' : ∀ k, k ≤ (acc ++ [c]).length →
          go .start ((acc ++ [c]).take k) = .needMore := by
        intro k hk
        by_cases hk' : k ≤ acc.length
        · have htake : (acc ++ [c]).take k = acc.take k :=
            List.take_append_of_le_length (by simpa [List.length_append] using hk')
          simpa [htake] using hacc k hk'
        · have hkEq : k = (acc ++ [c]).length := by
            have hlt : k ≤ acc.length + 1 := by simpa [hlen] using hk
            omega
          rw [hkEq, List.take_length]
          exact hneed
      have ih' := ih (acc ++ [c]) hacc' (by simpa [List.append_assoc] using h)
      have hjoin : (acc ++ [c]) ++ cs = acc ++ (c :: cs) := by simp [List.append_assoc]
      have hwalk : walk acc (c :: cs) = walk (acc ++ [c]) cs := by
        simp [walk, hneed]
      rw [hjoin] at ih'
      rw [hwalk]
      refine ⟨ih'.1, ih'.2.1, ?_, ih'.2.2.2⟩
      · exact Nat.le_trans (by simp [List.length_append]) ih'.2.2.1
    | inr hdone =>
      have hwalk : walk acc (c :: cs) = (acc ++ [c]).length := by
        simp [walk, hdone]
      have hjoin : acc ++ (c :: cs) = (acc ++ [c]) ++ cs := by
        simp [List.append_assoc]
      have htake : (acc ++ (c :: cs)).take (acc ++ [c]).length = acc ++ [c] := by
        rw [hjoin, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hwalk, htake]
        exact hdone
      · intro k hk
        rw [hwalk] at hk
        have hk' : k ≤ acc.length := Nat.lt_succ_iff.mp (by simpa [hlen] using hk)
        have hle1 : k ≤ (acc ++ [c]).length :=
          Nat.le_trans hk' (by simp [List.length_append])
        rw [hjoin, List.take_append_of_le_length hle1, List.take_append_of_le_length hk']
        exact hacc k hk'
      · simp [hwalk, hlen]
      · simp [hwalk, hlen, List.length_append]

private theorem decisionLength_done (bs : List UInt8) (req : Request)
    (h : go .start bs = .done req) :
    go .start (bs.take (decisionLength bs)) = .done req ∧
      (∀ k, k < decisionLength bs → go .start (bs.take k) = .needMore) ∧
      decisionLength bs ≤ bs.length := by
  have hacc : ∀ k, k ≤ ([] : List UInt8).length →
      go .start (([] : List UInt8).take k) = .needMore := by
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [go_start_nil]
  have hw := walk_done [] bs req hacc (by simpa using h)
  simp only [List.length_nil] at hw
  unfold decisionLength
  exact ⟨hw.1, hw.2.1, hw.2.2.2⟩

private theorem walk_suffix (acc cs post : List UInt8)
    (hacc : go .start acc = .needMore)
    (hcs : go .start (acc ++ cs) ≠ .needMore)
    (hmin : ∀ ds es, cs = ds ++ es → es ≠ [] → go .start (acc ++ ds) = .needMore) :
    walk acc (cs ++ post) = (acc ++ cs).length := by
  induction cs generalizing acc with
  | nil =>
    simp at hcs
    exact absurd hacc hcs
  | cons c cs ih =>
    cases h1 : go .start (acc ++ [c]) with
    | needMore =>
      simp only [List.cons_append, walk, h1]
      have hcs' : go .start ((acc ++ [c]) ++ cs) ≠ .needMore := by
        simpa [List.append_assoc] using hcs
      have hmin' : ∀ ds es, cs = ds ++ es → es ≠ [] →
          go .start ((acc ++ [c]) ++ ds) = .needMore := by
        intro ds es hsplit hne
        have hpre : c :: cs = (c :: ds) ++ es := by simp [hsplit]
        simpa [List.append_assoc, List.cons_append] using hmin (c :: ds) es hpre hne
      have ih' := ih (acc ++ [c]) h1 hcs' hmin'
      simpa [List.append_assoc, List.length_append] using ih'
    | done req =>
      cases cs with
      | nil =>
        simp [List.cons_append, walk, h1]
      | cons c' cs' =>
        have hbad := hmin [c] (c' :: cs') (by simp) (by simp)
        rw [hbad] at h1
        cases h1
    | error e =>
      cases cs with
      | nil =>
        simp [List.cons_append, walk, h1]
      | cons c' cs' =>
        have hbad := hmin [c] (c' :: cs') (by simp) (by simp)
        rw [hbad] at h1
        cases h1

private theorem decisionLength_append (pre post : List UInt8) (req : Request)
    (h : go .start pre = .done req) :
    decisionLength (pre ++ post) = decisionLength pre := by
  have hdone := decisionLength_done pre req h
  have hn : decisionLength pre ≤ pre.length := hdone.2.2
  have htake : pre = pre.take (decisionLength pre) ++ pre.drop (decisionLength pre) :=
    (List.take_append_drop (decisionLength pre) pre).symm
  have hdec : go .start (pre.take (decisionLength pre)) ≠ .needMore := by
    rw [hdone.1]
    intro hneed
    cases hneed
  have hproper : ∀ ds es, pre.take (decisionLength pre) = ds ++ es → es ≠ [] →
      go .start ds = .needMore := by
    intro ds es hsplit hne
    have hpos : 0 < es.length := by
      cases es with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have htlen : (pre.take (decisionLength pre)).length = decisionLength pre :=
      List.length_take_of_le hn
    have hlen : ds.length < decisionLength pre := by
      have hsum := congrArg List.length hsplit
      rw [List.length_append, htlen] at hsum
      omega
    have hds : ds = pre.take ds.length := by
      have htakeDs : (pre.take (decisionLength pre)).take ds.length = ds := by
        rw [hsplit, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have hmin : (pre.take (decisionLength pre)).take ds.length = pre.take ds.length := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlen)]
      exact htakeDs.symm.trans hmin
    have hgoal := hdone.2.1 ds.length hlen
    rw [← hds] at hgoal
    exact hgoal
  have hsuf := walk_suffix [] (pre.take (decisionLength pre))
    (pre.drop (decisionLength pre) ++ post) go_start_nil hdec hproper
  rw [← List.append_assoc, ← htake] at hsuf
  simp only [List.nil_append] at hsuf
  have htlen : (pre.take (decisionLength pre)).length = decisionLength pre :=
    List.length_take_of_le hn
  rw [htlen] at hsuf
  simpa [decisionLength] using hsuf

private theorem go_start_grammar (bytes : List UInt8) (req : Request)
    (h : go .start bytes = .done req) :
    ∃ wire rest, bytes = wire ++ rest ∧ requestGrammar wire req := by
  simpa [PhaseDone] using go_completes .start bytes req h

end Parse

/-- `done` reports the request and how many bytes of the buffer it consumed. -/
inductive ReqParse where
  | done (request : Request) (consumed : Nat)
  | needMore
  | error (reason : String)
  deriving BEq

/-- Parse one origin-form request from `bytes`. Total on every buffer.
`consumed` is the length of the shortest prefix that is already `done`. -/
def parseRequest (bytes : ByteArray) : ReqParse :=
  match Parse.go .start bytes.toList with
  | .done req => .done req (Parse.decisionLength bytes.toList)
  | .needMore => .needMore
  | .error e => .error e

theorem parseRequest_empty : parseRequest ByteArray.empty = .needMore := by
  simp [parseRequest, ByteArray.toList_empty, Parse.go_start_nil]

private theorem parseRequest_go {bytes : ByteArray} {req : Request} {n : Nat}
    (h : parseRequest bytes = .done req n) :
    Parse.go .start bytes.toList = .done req ∧ n = Parse.decisionLength bytes.toList := by
  cases hgo : Parse.go .start bytes.toList with
  | done req' =>
    simp [parseRequest, hgo] at h
    obtain ⟨hreq, hn⟩ := h
    subst hreq
    exact ⟨rfl, hn.symm⟩
  | needMore => simp [parseRequest, hgo] at h
  | error _ => simp [parseRequest, hgo] at h

/-- A `done` parse is a prefix of the buffer in the RFC 9112 grammar this codec accepts.
Bytes after that prefix are not part of the message. -/
theorem parseRequest_sound (bytes : ByteArray) (req : Request) (n : Nat)
    (h : parseRequest bytes = .done req n) :
    ∃ wire rest, bytes.toList = wire ++ rest ∧ requestGrammar wire req := by
  exact Parse.go_start_grammar bytes.toList req (parseRequest_go h).1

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

/-- An accepted length uses `Content-Length` or `Transfer-Encoding`, not both. -/
private theorem lengthPlan_exclusive {hs : List Field} {plan : LengthPlan}
    (h : lengthPlan hs = .ok plan) :
    fieldValues hs HeaderName.contentLength = [] ∨
      fieldValues hs HeaderName.transferEncoding = [] := by
  match hte : fieldValues hs HeaderName.transferEncoding with
  | [] => exact Or.inr rfl
  | _ :: _ =>
    match hcl : fieldValues hs HeaderName.contentLength with
    | [] => exact Or.inl rfl
    | _ :: _ => simp [lengthPlan, hte, hcl] at h

private theorem bodyBytes_trailers_clear {hs : List Field} {wire dec : List UInt8}
    {ts : List Field} (hb : BodyBytes hs wire dec ts) :
    fieldValues ts HeaderName.contentLength = [] ∧
      fieldValues ts HeaderName.transferEncoding = [] := by
  cases hb
  case empty => simp [fieldValues]
  case fixed => simp [fieldValues]
  case chunked hplan hsafe hc =>
    refine ⟨fieldValues_miss ?_, fieldValues_miss ?_⟩
    · intro f hf
      have hforb := hsafe f hf
      simp [forbiddenTrailerName, Bool.or_eq_false_iff] at hforb
      exact hforb.1.1
    · intro f hf
      have hforb := hsafe f hf
      simp [forbiddenTrailerName, Bool.or_eq_false_iff] at hforb
      exact hforb.1.2

private theorem bodyBytes_plan {hs : List Field} {wire dec : List UInt8} {ts : List Field}
    (hb : BodyBytes hs wire dec ts) : ∃ plan, lengthPlan hs = .ok plan := by
  cases hb
  case empty => exact ⟨.empty, by assumption⟩
  case fixed => exact ⟨.fixed (by assumption), by assumption⟩
  case chunked => exact ⟨.chunked, by assumption⟩

private theorem requestGrammar_oneFraming {wire : List UInt8} {req : Request}
    (hg : requestGrammar wire req) :
    fieldValues req.headers HeaderName.contentLength = [] ∨
      fieldValues req.headers HeaderName.transferEncoding = [] := by
  rcases hg with ⟨_, _, _, _, main, ts, _, _, _, _, _, hb, hheaders, _⟩
  rcases bodyBytes_plan hb with ⟨_, hp⟩
  have hmain := lengthPlan_exclusive hp
  have hts := bodyBytes_trailers_clear hb
  rw [hheaders, fieldValues_append, fieldValues_append, hts.1, hts.2, List.append_nil,
    List.append_nil]
  exact hmain

/-- A complete request uses one body delimiter. `Content-Length` and
`Transfer-Encoding: chunked` are not both present, so they cannot both decide the length. -/
theorem parseRequest_oneFraming (bytes : ByteArray) (req : Request) (n : Nat)
    (h : parseRequest bytes = .done req n) :
    fieldValues req.headers HeaderName.contentLength = [] ∨
      fieldValues req.headers HeaderName.transferEncoding = [] := by
  rcases parseRequest_sound bytes req n h with ⟨_, _, _, hg⟩
  exact requestGrammar_oneFraming hg

private theorem toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) (hi : i ≤ bs.size) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction hdiff : bs.size - i generalizing i r with
  | zero =>
    have hi' : i = bs.size := by omega
    subst hi'
    rw [ByteArray.toList.loop]
    have hnot : ¬ bs.size < bs.size := Nat.lt_irrefl _
    simp [hnot, ByteArray.size_data, Array.length_toList]
  | succ k ih =>
    have hlt : i < bs.size := by omega
    rw [ByteArray.toList.loop]
    simp [hlt]
    have hlen : i < bs.data.toList.length := by
      simpa [Array.length_toList, ByteArray.size_data] using hlt
    have hget : bs.data.toList[i]'hlen = bs.get! i := by
      rw [Array.getElem_toList]
      rw [← getElem!_pos bs.data i (by simpa [ByteArray.size_data] using hlt)]
      rfl
    rw [ih (i + 1) (bs.get! i :: r) (by omega) (by omega), List.reverse_cons,
      List.drop_eq_getElem_cons hlen, hget]
    simp [List.append_assoc]

private theorem toList_eq_data_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, toList_loop bs 0 [] (Nat.zero_le _), List.drop_zero]

theorem toByteArray_toList (l : List UInt8) : l.toByteArray.toList = l := by
  simp [toList_eq_data_toList]

/-- `n` is the length of the shortest prefix of `bytes` that parses as `done req`. -/
theorem parseRequest_consumed (bytes : ByteArray) (req : Request) (n : Nat)
    (h : parseRequest bytes = .done req n) :
    n ≤ bytes.toList.length ∧
      parseRequest (bytes.toList.take n).toByteArray = .done req n ∧
      ∀ k, k < n → parseRequest (bytes.toList.take k).toByteArray = .needMore := by
  have hg := parseRequest_go h
  have hnEq : n = Parse.decisionLength bytes.toList := hg.2
  subst hnEq
  have hd := Parse.decisionLength_done bytes.toList req hg.1
  have hlen : (bytes.toList.take (Parse.decisionLength bytes.toList)).length =
      Parse.decisionLength bytes.toList := List.length_take_of_le hd.2.2
  have hd2 := Parse.decisionLength_done (bytes.toList.take (Parse.decisionLength bytes.toList)) req hd.1
  have hdlen : Parse.decisionLength (bytes.toList.take (Parse.decisionLength bytes.toList)) =
      Parse.decisionLength bytes.toList := by
    have hle : Parse.decisionLength (bytes.toList.take (Parse.decisionLength bytes.toList)) ≤
        Parse.decisionLength bytes.toList := by
      simpa [hlen] using hd2.2.2
    cases Nat.lt_or_eq_of_le hle with
    | inr heq => exact heq
    | inl hlt =>
      have hgot := hd2.1
      have heqTake :
          (bytes.toList.take (Parse.decisionLength bytes.toList)).take
              (Parse.decisionLength (bytes.toList.take (Parse.decisionLength bytes.toList))) =
            bytes.toList.take
              (Parse.decisionLength (bytes.toList.take (Parse.decisionLength bytes.toList))) := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rw [heqTake] at hgot
      have hbad := hd.2.1 _ hlt
      rw [hgot] at hbad
      cases hbad
  refine ⟨hd.2.2, ?_, ?_⟩
  · have hlist := toByteArray_toList (bytes.toList.take (Parse.decisionLength bytes.toList))
    simp [parseRequest, hlist, hd.1, hdlen]
  · intro k hk
    have hlist := toByteArray_toList (bytes.toList.take k)
    simp [parseRequest, hlist, hd.2.1 k hk]

theorem toList_append (a b : ByteArray) :
    (a ++ b).toList = a.toList ++ b.toList := by
  simp [toList_eq_data_toList]

/-- A cut across a buffer is `needMore`, or it is a final answer that parsing the
concatenation repeats. Appending bytes does not change a committed `done` or `error`,
including the consumed count. -/
theorem parseRequest_prefix (pre post : ByteArray) :
    parseRequest pre = .needMore ∨ parseRequest (pre ++ post) = parseRequest pre := by
  have happ : (pre ++ post).toList = pre.toList ++ post.toList := toList_append pre post
  have hg := Parse.go_prefix .start pre.toList post.toList
  cases hpre : Parse.go .start pre.toList with
  | needMore =>
    left
    simp [parseRequest, hpre]
  | error e =>
    right
    cases hg with
    | inl hneed =>
      rw [hpre] at hneed
      cases hneed
    | inr heq =>
      simp [parseRequest, hpre, happ, heq]
  | done req =>
    right
    cases hg with
    | inl hneed =>
      rw [hpre] at hneed
      cases hneed
    | inr heq =>
      have hlen := Parse.decisionLength_append pre.toList post.toList req (by simpa [happ] using hpre)
      simp [parseRequest, hpre, happ, heq, hlen]

private theorem foldl_append_append (acc : ByteArray) (ys : List ByteArray) :
    ys.foldl (· ++ ·) acc = acc ++ ys.foldl (· ++ ·) ByteArray.empty := by
  induction ys generalizing acc with
  | nil => simp [ByteArray.append_empty]
  | cons y ys ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (acc ++ y), ByteArray.append_assoc, ← ih y,
      ByteArray.empty_append]

/-- Every split of a buffer into chunks agrees with parsing their concatenation.
The prefix of the first `k` chunks is `needMore`, or that answer is the answer of the whole buffer. -/
theorem parseRequest_chunks (chunks : List ByteArray) (k : Nat) :
    parseRequest ((chunks.take k).foldl (· ++ ·) ByteArray.empty) = .needMore ∨
      parseRequest (chunks.foldl (· ++ ·) ByteArray.empty) =
        parseRequest ((chunks.take k).foldl (· ++ ·) ByteArray.empty) := by
  have hcat : chunks.foldl (· ++ ·) ByteArray.empty =
      (chunks.take k).foldl (· ++ ·) ByteArray.empty ++
        (chunks.drop k).foldl (· ++ ·) ByteArray.empty := by
    rw [congrArg (List.foldl (· ++ ·) ByteArray.empty) (List.take_append_drop k chunks).symm]
    rw [List.foldl_append]
    exact foldl_append_append _ _
  simpa [hcat] using
    parseRequest_prefix
      ((chunks.take k).foldl (· ++ ·) ByteArray.empty)
      ((chunks.drop k).foldl (· ++ ·) ByteArray.empty)

private def fld (name value : String) : Field :=
  match HeaderName.of? name, FieldValue.of? value with
  | some n, some v => { name := n, value := v }
  | _, _ => { name := HeaderName.host, value := FieldValue.empty }

private def origin (s : String) : Target :=
  match Target.ofOrigin? s with
  | some t => t
  | none => Target.root

private def p (s : String) : ReqParse :=
  parseRequest s.toByteArray

private def whole (s : String) (req : Request) : Bool :=
  p s == .done req s.toByteArray.size

#guard parseRequest ByteArray.empty == .needMore
#guard p "" == .needMore
#guard p "GET" == .needMore
#guard p "GET / HTTP/1.1\r" == .needMore
#guard p "GET / HTTP/1.1\r\nHost: ex" == .needMore
#guard p "\r" == .needMore
#guard p "\r\n" == .needMore
#guard p "\nGET / HTTP/1.1\r\n\r\n" == .error "bare LF"
#guard p "GET /\r " == .error "CR not followed by LF"

#guard whole "GET / HTTP/1.1\r\n\r\n" (Request.get Target.root)
#guard whole "\r\nGET / HTTP/1.1\r\nHost: example.com\r\n\r\n" (Request.get Target.root [fld "Host" "example.com"])
#guard whole "HEAD /x HTTP/1.1\r\n\r\n" { method := Method.head, target := origin "/x", headers := [], body := ByteArray.empty }
#guard whole "PUT /x HTTP/1.1\r\n\r\n" { method := Method.put, target := origin "/x", headers := [], body := ByteArray.empty }
#guard whole "DELETE /x HTTP/1.1\r\n\r\n" { method := Method.delete, target := origin "/x", headers := [], body := ByteArray.empty }

#guard p "GOT / HTTP/1.1\r\n\r\n" == .error "bad method"
#guard p "put / HTTP/1.1\r\n\r\n" == .error "bad method"
#guard p "GET / HTTP/1.0\r\n\r\n" == .error "bad version"
#guard p "GET * HTTP/1.1\r\n\r\n" == .error "bad target"
#guard p "GET / HTTP/1.1\r\n\r\nX" == p "GET / HTTP/1.1\r\n\r\n"
#guard p "GOT / HTTP/1.1\r\n\r\nMORE" == p "GOT / HTTP/1.1\r\n\r\n"

#guard
  match p "GET /s?q=1 HTTP/1.1\r\n\r\n" with
  | .done r _ => r.method == .get && r.target == origin "/s?q=1" && r.body == ByteArray.empty
  | _ => false

#guard
  match p "GET /p? HTTP/1.1\r\n\r\n" with
  | .done r _ => r.target == origin "/p?"
  | _ => false

#guard
  match p "GET / HTTP/1.1\r\nCoNtEnT-LeNgTh: 0\r\n\r\n" with
  | .done r _ =>
    r.body == ByteArray.empty &&
      r.headers.head?.map (fun f => f.name.value) == some "CoNtEnT-LeNgTh"
  | _ => false

#guard whole "POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nhello" (Request.post Target.root "hello".toByteArray [fld "Content-Length" "5"])
#guard p "POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nhel" == .needMore
#guard p "POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nhello!" ==
  p "POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nhello"
#guard whole "POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nab\r\nc" (Request.post Target.root "ab\r\nc".toByteArray [fld "Content-Length" "5"])
#guard whole "POST / HTTP/1.1\r\nContent-Length: 1\r\nContent-Length: 1\r\n\r\nZ" (Request.post Target.root "Z".toByteArray
    [fld "Content-Length" "1", fld "Content-Length" "1"])
#guard p "POST / HTTP/1.1\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\n" ==
  .error "disagreeing Content-Length"
#guard p "POST / HTTP/1.1\r\nContent-Length: n\r\n\r\n" == .error "bad Content-Length"
#guard whole "POST / HTTP/1.1\r\n\r\n" (Request.post Target.root ByteArray.empty)

#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n" (Request.post Target.root "hello".toByteArray [fld "Transfer-Encoding" "chunked"])
#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nWiki\r\n5\r\npedia\r\n0\r\n\r\n" (Request.post Target.root "Wikipedia".toByteArray [fld "Transfer-Encoding" "chunked"])
#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: Chunked\r\n\r\n0\r\n\r\n" (Request.post Target.root ByteArray.empty [fld "Transfer-Encoding" "Chunked"])
#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5;a=b\r\nhello\r\n0\r\n\r\n" (Request.post Target.root "hello".toByteArray [fld "Transfer-Encoding" "chunked"])
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5;a b\r\nhello\r\n0\r\n\r\n" ==
  .error "bad chunk extension"
#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5 ;a=b\r\nhello\r\n0\r\n\r\n" (Request.post Target.root "hello".toByteArray [fld "Transfer-Encoding" "chunked"])
#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5;a =b\r\nhello\r\n0\r\n\r\n" (Request.post Target.root "hello".toByteArray [fld "Transfer-Encoding" "chunked"])
#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5;a= b\r\nhello\r\n0\r\n\r\n" (Request.post Target.root "hello".toByteArray [fld "Transfer-Encoding" "chunked"])
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5 \r\nhello\r\n0\r\n\r\n" ==
  .error "bad chunk extension"
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5;a=b \r\nhello\r\n0\r\n\r\n" ==
  .error "bad chunk extension"
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nContent-Length: 1\r\n\r\n" ==
  .error "forbidden trailer"
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nTransfer-Encoding: chunked\r\n\r\n" ==
  .error "forbidden trailer"
#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nab\r\nc\r\n0\r\n\r\n" (Request.post Target.root "ab\r\nc".toByteArray [fld "Transfer-Encoding" "chunked"])
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello" == .needMore
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r" == .needMore
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n" == .needMore
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhelloX\r\n0\r\n\r\n" ==
  .error "chunk data not followed by CRLF"
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: gzip\r\n\r\n" ==
  .error "unsupported Transfer-Encoding"
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: gzip\r\n" == .needMore
#guard p "POST / HTTP/1.1\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n" ==
  .error "both Content-Length and Transfer-Encoding"
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n" ==
  .error "multiple Transfer-Encoding"
#guard whole "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX-Trace: abc\r\n\r\n" (Request.post Target.root ByteArray.empty
    [fld "Transfer-Encoding" "chunked", fld "X-Trace" "abc"])
#guard p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\nNEXT" ==
  p "POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n"

#guard whole "GET / HTTP/1.1\r\nHost: example.com\r\nAccept: text/html\r\n\r\n" (Request.get Target.root [fld "Host" "example.com", fld "Accept" "text/html"])

end Web.Http
