/-
TCP read loop. Each `recv` is one chunk. The loop appends that chunk and calls
`parseRequest`. It does not read `Content-Length` or chunked framing.
A `done` result keeps the bytes after the consumed prefix, plus every chunk
the loop did not need. That suffix is the pipelined tail.
`poll` is that parse on the bytes already read. `Web/Http/Server.lean` calls
it after each `recv`. TLS, HTTP/2, HTTP/3, and a client are outside this loop.
-/

import Web.Http.Parse

namespace Web.Http

/-- One request read from the socket, with the bytes that follow it. -/
inductive Read where
  | done (request : Request) (tail : ByteArray)
  | needMore
  | error (reason : String)
  deriving BEq

/-- Bytes of every chunk, in order. -/
def concatChunks (chunks : List ByteArray) : ByteArray :=
  chunks.foldl (· ++ ·) ByteArray.empty

/-- Feed a buffer and the chunks still unread.
The next chunk is appended only while `parseRequest` returns `needMore`.
A `done` result keeps the unread suffix of the buffer and the chunks not fed. -/
def feed (acc : ByteArray) : List ByteArray → Read
  | [] =>
    match parseRequest acc with
    | .done req n => .done req ((acc.toList.drop n).toByteArray)
    | .needMore => .needMore
    | .error e => .error e
  | c :: cs =>
    match parseRequest acc with
    | .needMore => feed (acc ++ c) cs
    | .done req n =>
      .done req ((acc.toList.drop n).toByteArray ++ concatChunks (c :: cs))
    | .error e => .error e

/-- One request from a sequence of TCP reads. -/
def readRequest (chunks : List ByteArray) : Read :=
  feed ByteArray.empty chunks

/-- One request in the bytes already read. `needMore` asks for the next `recv`. -/
def poll (buf : ByteArray) : Read :=
  feed buf []

private theorem foldl_append_append (acc : ByteArray) (ys : List ByteArray) :
    ys.foldl (· ++ ·) acc = acc ++ ys.foldl (· ++ ·) ByteArray.empty := by
  induction ys generalizing acc with
  | nil => simp [ByteArray.append_empty]
  | cons y ys ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (acc ++ y), ByteArray.append_assoc, ← ih y,
      ByteArray.empty_append]

private theorem foldl_cons_append (acc c : ByteArray) (cs : List ByteArray) :
    (c :: cs).foldl (· ++ ·) acc = acc ++ cs.foldl (· ++ ·) c := by
  rw [List.foldl_cons, foldl_append_append (acc ++ c) cs, foldl_append_append c cs,
    ByteArray.append_assoc]

/-- `feed` agrees with `parseRequest` of the concatenation.
On `done`, `tail` is the bytes after the consumed prefix. -/
private theorem feed_spec (acc : ByteArray) (chunks : List ByteArray) :
    match feed acc chunks with
    | .needMore => parseRequest (chunks.foldl (· ++ ·) acc) = .needMore
    | .error e => parseRequest (chunks.foldl (· ++ ·) acc) = .error e
    | .done req tail =>
        ∃ n, parseRequest (chunks.foldl (· ++ ·) acc) = .done req n ∧
          tail.toList = (chunks.foldl (· ++ ·) acc).toList.drop n := by
  induction chunks generalizing acc with
  | nil =>
    cases h : parseRequest acc with
    | needMore => simp [feed, h]
    | error e => simp [feed, h]
    | done req n =>
      simp [feed, h]
      exact toByteArray_toList (acc.toList.drop n)
  | cons c cs ih =>
    cases h : parseRequest acc with
    | needMore =>
      have hstep : feed acc (c :: cs) = feed (acc ++ c) cs := by simp [feed, h]
      rw [hstep, List.foldl_cons]
      exact ih (acc ++ c)
    | error e =>
      simp [feed, h]
      have hpre := parseRequest_prefix acc (cs.foldl (· ++ ·) c)
      cases hpre with
      | inl hneed =>
        rw [h] at hneed
        cases hneed
      | inr heq =>
        rw [← foldl_cons_append, List.foldl_cons] at heq
        simpa [h] using heq
    | done req n =>
      simp [feed, h]
      have hpre := parseRequest_prefix acc (cs.foldl (· ++ ·) c)
      cases hpre with
      | inl hneed =>
        rw [h] at hneed
        cases hneed
      | inr heq =>
        refine ⟨n, ?_, ?_⟩
        · rw [← foldl_cons_append, List.foldl_cons] at heq
          simpa [h] using heq
        · have hle := (parseRequest_consumed acc req n h).1
          have hcat : concatChunks (c :: cs) = cs.foldl (· ++ ·) c := by
            simp [concatChunks, List.foldl_cons]
          have hfold : cs.foldl (· ++ ·) (acc ++ c) = acc ++ cs.foldl (· ++ ·) c := by
            rw [← List.foldl_cons, foldl_cons_append]
          rw [toList_append, toByteArray_toList, hcat, hfold, toList_append,
            List.drop_append_of_le_length hle]

/-- `poll` is `parseRequest` of the buffer. On `done`, `tail` is the bytes after `n`. -/
theorem poll_spec (buf : ByteArray) :
    match poll buf with
    | .needMore => parseRequest buf = .needMore
    | .error e => parseRequest buf = .error e
    | .done req tail =>
        ∃ n, parseRequest buf = .done req n ∧ tail.toList = buf.toList.drop n := by
  simpa [poll, List.foldl_nil] using feed_spec buf []

/-- A `done` loop keeps the pipelined tail: the bytes of the concatenation after `n`. -/
theorem readRequest_tail (chunks : List ByteArray) (req : Request) (tail : ByteArray)
    (h : readRequest chunks = .done req tail) :
    ∃ n, parseRequest (concatChunks chunks) = .done req n ∧
      tail.toList = (concatChunks chunks).toList.drop n := by
  have hv := feed_spec ByteArray.empty chunks
  rw [readRequest] at h
  simp [h] at hv
  exact hv

/-- A cut after `k` chunks is `needMore`, or the loop's answer is that final parse
and the tail is the rest of the full concatenation. -/
theorem readRequest_chunks (chunks : List ByteArray) (k : Nat) :
    match parseRequest (concatChunks (chunks.take k)) with
    | .needMore => True
    | .error e => readRequest chunks = .error e
    | .done req n =>
        ∃ tail, readRequest chunks = .done req tail ∧
          tail.toList = (concatChunks chunks).toList.drop n := by
  have hc := parseRequest_chunks chunks k
  rw [← concatChunks, ← concatChunks] at hc
  have hv := feed_spec ByteArray.empty chunks
  rw [← readRequest, ← concatChunks] at hv
  cases hp : parseRequest (concatChunks (chunks.take k)) with
  | needMore => trivial
  | error e =>
    have heq : parseRequest (concatChunks chunks) = .error e := by
      cases hc with
      | inl hneed => simp [hp] at hneed
      | inr heq => simpa [hp] using heq
    cases hread : readRequest chunks with
    | error e' =>
      simp [hread] at hv
      rw [heq] at hv
      cases hv
      rfl
    | needMore =>
      simp [hread] at hv
      rw [heq] at hv
      cases hv
    | done _ _ =>
      simp [hread] at hv
      rcases hv with ⟨_, hv, _⟩
      rw [heq] at hv
      cases hv
  | done req n =>
    have heq : parseRequest (concatChunks chunks) = .done req n := by
      cases hc with
      | inl hneed => simp [hp] at hneed
      | inr heq => simpa [hp] using heq
    cases hread : readRequest chunks with
    | done req' tail =>
      simp [hread] at hv
      rcases hv with ⟨n', hv, htail⟩
      rw [heq] at hv
      cases hv
      exact ⟨tail, rfl, htail⟩
    | needMore =>
      simp [hread] at hv
      rw [heq] at hv
      cases hv
    | error _ =>
      simp [hread] at hv
      rw [heq] at hv
      cases hv

private def splitBytes : List UInt8 → List ByteArray
  | [] => []
  | b :: bs => ⟨#[b]⟩ :: splitBytes bs

private def chunksOf (s : String) : List ByteArray :=
  splitBytes s.toByteArray.data.toList

private def postHello : String :=
  "POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nhello"

#guard poll ByteArray.empty == .needMore
#guard readRequest [] == .needMore
#guard readRequest (chunksOf "GET / HTTP/1.1\r\n\r\n") ==
  .done (Request.get Target.root) ByteArray.empty
#guard readRequest (chunksOf "GET / HTTP/1.1\r") == .needMore
#guard readRequest (chunksOf "GOT / HTTP/1.1\r\n\r\nMORE") == .error "bad method"
#guard match readRequest (chunksOf (postHello ++ "NEXT")) with
  | .done req tail =>
      parseRequest postHello.toByteArray == .done req postHello.toByteArray.size &&
        tail == "NEXT".toByteArray
  | _ => false
#guard readRequest
    ["POST / HTTP/1.1\r\nContent-Length: 5\r\n\r\nhel".toByteArray, "loNEXT".toByteArray] ==
  readRequest (chunksOf (postHello ++ "NEXT"))
#guard match readRequest (chunksOf (postHello ++ "GET / HTTP/1.1\r\n\r\n")) with
  | .done _ tail =>
      parseRequest tail == .done (Request.get Target.root) tail.size
  | _ => false

end Web.Http
