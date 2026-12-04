/-
Cleartext HTTP/1.1 server.

`listen` binds a TCP socket and accepts connections. Each connection reads a
chunk and calls `poll`. `poll` is `parseRequest` on the bytes already read, so
this loop has no framing policy of its own. A `done` result steps the `App`
and writes `onWire`. For every method except `HEAD`, `onWire` is
`serializeResponse`. A `HEAD` response keeps the header block and omits the
body. The unread suffix stays in the buffer, so a pipelined request is the
next `poll`.

One `Std.Mutex` wraps the application state. Each `step` runs alone.
`Connection: close` ends the connection after that response. A parse error or
a buffer past `maxPending` is a 400, then the connection closes. TLS, HTTP/2,
and HTTP/3 stay outside.
-/

import Std.Async
import Std.Net
import Std.Sync
import Web.App
import Web.Http.Framing
import Web.Http.Headers
import Web.Http.Loop
import Web.Http.Serialize

namespace Web.Http

open Std
open Std.Async
open Std.Net

/-- Bytes held for one connection before a finished request. -/
def maxPending : Nat := 1048576

/-- Bytes asked of one `recv`. -/
def recvChunk : UInt64 := 16384

/-- `127.0.0.1` at `port`. -/
def loopback (port : UInt16) : SocketAddress :=
  .v4 ⟨.ofParts 127 0 0 1, port⟩

private def connectionName : HeaderName :=
  ⟨"Connection", by native_decide⟩

private def isOws (c : Char) : Bool :=
  c = ' ' || c = '\t'

private def trimList (cs : List Char) : List Char :=
  (cs.dropWhile isOws).reverse.dropWhile isOws |>.reverse

private def splitComma : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let rest := splitComma cs
    if c = ',' then
      [] :: rest
    else
      match rest with
      | [] => [[c]]
      | t :: ts => (c :: t) :: ts

/-- Comma-separated tokens, trimmed, folded to lower case. -/
private def headerTokens (s : String) : List String :=
  (splitComma s.toList).map fun cs =>
    String.ofList ((trimList cs).map lowerAscii)

/-- The request asks to close after this response. -/
def connectionClose (req : Request) : Bool :=
  match lookup req.headers connectionName with
  | none => false
  | some v => (headerTokens v.value).any (· == "close")

private def closeField : Field :=
  match FieldValue.of? "close" with
  | some v => { name := connectionName, value := v }
  | none => { name := connectionName, value := FieldValue.empty }

/-- Append `Connection: close`. The body is unchanged. -/
def closing (resp : Response) : Response :=
  { resp with headers := resp.headers ++ [closeField] }

private def textType : Field :=
  match HeaderName.of? "Content-Type", FieldValue.of? "text/plain; charset=utf-8" with
  | some n, some v => { name := n, value := v }
  | _, _ => { name := HeaderName.contentType, value := FieldValue.empty }

/-- A plain-text response with `Content-Length`. -/
def textResponse (status : Status) (text : String) : Response :=
  let body := text.toByteArray
  { status, headers := [textType, contentLengthField body.size], body := body }

/-- Bytes written for this response. `HEAD` omits the body. -/
def onWire (req : Request) (resp : Response) : ByteArray :=
  match req.method with
  | .head => (responseHead resp).toByteArray
  | .get | .post | .put | .delete => serializeResponse resp

theorem onWire_head (req : Request) (resp : Response) (h : req.method = .head) :
    onWire req resp = (responseHead resp).toByteArray := by
  cases hmethod : req.method with
  | head => simp [onWire, hmethod]
  | get | post | put | delete =>
    rw [h] at hmethod
    cases hmethod

theorem onWire_serialize (req : Request) (resp : Response) (h : req.method ≠ .head) :
    onWire req resp = serializeResponse resp := by
  cases hmethod : req.method with
  | head => exact absurd hmethod h
  | get | post | put | delete => simp [onWire, hmethod]

private def fieldOf (name value : String) : Field :=
  match HeaderName.of? name, FieldValue.of? value with
  | some n, some v => { name := n, value := v }
  | _, _ => { name := HeaderName.host, value := FieldValue.empty }

private def badRequestResponse : Response :=
  closing (textResponse Status.badRequest "bad request")

private def tooLargeResponse : Response :=
  closing (textResponse Status.badRequest "request too large")

#guard connectionClose (Request.get Target.root [fieldOf "Connection" "close"])
#guard connectionClose (Request.get Target.root [fieldOf "Connection" "Keep-Alive, Close"])
#guard !connectionClose (Request.get Target.root)
#guard !connectionClose (Request.get Target.root [fieldOf "Connection" "keep-alive"])
#guard onWire (Request.get Target.root) (Response.ok "hi".toByteArray) ==
  serializeResponse (Response.ok "hi".toByteArray)
#guard onWire ({ Request.get Target.root with method := .head }) (Response.ok "hi".toByteArray) ==
  (responseHead (Response.ok "hi".toByteArray)).toByteArray
#guard (textResponse Status.badRequest "bad request").body == "bad request".toByteArray

private def stepApp {S : Type} (app : App S) (cell : Mutex S) (req : Request) : Async Response :=
  cell.atomically do
    let s ← get
    let next := app.step req s
    set next.1
    pure next.2

private def connection {S : Type} (client : TCP.Socket.Client) (cell : Mutex S)
    (app : App S) : Async Unit := do
  let mut buf : ByteArray := ByteArray.empty
  let mut alive := true
  while alive do
    match poll buf with
    | .needMore =>
      if buf.size ≥ maxPending then
        client.send (serializeResponse tooLargeResponse)
        alive := false
      else
        match ← client.recv? recvChunk with
        | none =>
          unless buf.isEmpty do
            client.send (serializeResponse badRequestResponse)
          alive := false
        | some chunk =>
          if buf.size + chunk.size > maxPending then
            client.send (serializeResponse tooLargeResponse)
            alive := false
          else
            buf := buf ++ chunk
    | .error _ =>
      client.send (serializeResponse badRequestResponse)
      alive := false
    | .done req tail =>
      let resp ← stepApp app cell req
      let resp := if connectionClose req then closing resp else resp
      client.send (onWire req resp)
      if connectionClose req then
        alive := false
      else
        buf := tail

private def handle {S : Type} (client : TCP.Socket.Client) (cell : Mutex S)
    (app : App S) : Async Unit := do
  try
    connection client cell app
  catch _ =>
    pure ()
  try
    client.shutdown
  catch _ =>
    pure ()

/-- Bind `addr` and serve `app` until the process stops.
The line on stdout is the bound address, after the socket is listening. -/
def listen {S : Type} (app : App S) (addr : SocketAddress) : IO Unit := do
  let cell ← Mutex.new app.init
  let socket ← TCP.Socket.Server.mk
  socket.bind addr
  socket.listen 1024
  socket.noDelay
  let bound ← socket.getSockName
  IO.println s!"listening on http://{bound}"
  (← IO.getStdout).flush
  Async.block do
    while true do
      let client ← socket.accept
      background (handle client cell app)

end Web.Http
