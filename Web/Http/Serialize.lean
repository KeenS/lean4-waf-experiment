/-
Serialize an HTTP/1.1 response (RFC 9112).

The status line is `HTTP/1.1`, then the three-digit code and reason phrase.
Each field is `name ":" SP value CRLF`, in list order. The body bytes are appended
unchanged after the header block. `Web/Http/Framing.lean` is what adds
`Content-Length` or `Transfer-Encoding: chunked`.
-/

import Web.Http.Message

namespace Web.Http

/-- One header field as `name ":" SP value`, without CRLF. -/
def fieldLine (f : Field) : String :=
  f.name.value ++ ": " ++ f.value.value

/-- Join lines with CRLF. The list's own strings are not given a trailing break. -/
def joinLines : List String → String
  | [] => ""
  | [s] => s
  | s :: t :: ts => s ++ "\r\n" ++ joinLines (t :: ts)

/-- Status line, then one string per header field. -/
def headLines (r : Response) : List String :=
  (version ++ " " ++ r.status.toString) :: r.headers.map fieldLine

/-- Status line and header block, including the blank line that ends the head. -/
def responseHead (r : Response) : String :=
  joinLines (headLines r) ++ "\r\n\r\n"

/-- Bytes of one response: head, then the body as stored. -/
def serializeResponse (r : Response) : ByteArray :=
  (responseHead r).toByteArray ++ r.body

private def fld (name value : String) : Field :=
  match HeaderName.of? name, FieldValue.of? value with
  | some n, some v => { name := n, value := v }
  | _, _ => { name := HeaderName.host, value := FieldValue.empty }

private def rawBody : Response :=
  Response.ok ⟨#[0, 255]⟩

#guard serializeResponse (Response.ok ByteArray.empty) == "HTTP/1.1 200 OK\r\n\r\n".toByteArray
#guard serializeResponse (Response.ok "hi".toByteArray) == "HTTP/1.1 200 OK\r\n\r\nhi".toByteArray
#guard serializeResponse {
    status := Status.notFound
    headers := [fld "Content-Type" "text/plain"]
    body := "no".toByteArray
  } == "HTTP/1.1 404 Not Found\r\nContent-Type: text/plain\r\n\r\nno".toByteArray
#guard serializeResponse {
    status := Status.ok
    headers := [fld "X-A" "1", fld "X-B" "2"]
    body := ByteArray.empty
  } == "HTTP/1.1 200 OK\r\nX-A: 1\r\nX-B: 2\r\n\r\n".toByteArray
#guard serializeResponse (Response.ok "ab\r\nc".toByteArray) ==
  "HTTP/1.1 200 OK\r\n\r\nab\r\nc".toByteArray
#guard (serializeResponse rawBody).extract
    ((serializeResponse rawBody).size - 2) (serializeResponse rawBody).size == ⟨#[0, 255]⟩

end Web.Http
