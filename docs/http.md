# HTTP/1.1

The framework carries its own total HTTP/1.1 codec. The proofs are about the functions the server runs. The reference is RFC 9110 and RFC 9112. The version is fixed at `HTTP/1.1`.

Modules live under `Web/Http/`.

| Module | Role |
| --- | --- |
| `Method.lean` | `GET`, `HEAD`, `POST`, `PUT`, `DELETE`. Tokens are case-sensitive. |
| `Status.lean` | A three-digit code, 100 through 999, and a reason phrase of HTAB, SP, or VCHAR. |
| `Headers.lean` | A header name is a non-empty token. `==` compares names by ASCII case. A field value cannot contain CR or LF. |
| `Target.lean` | Origin-form: an absolute path and an optional query. `/path` and `/path?` differ. |
| `Message.lean` | `Request` and `Response`. The body is a `ByteArray` after framing has been removed. |
| `Parse.lean` | `parseRequest : ByteArray → ParseResult Request`. Total. |
| `Serialize.lean` | `serializeResponse : Response → ByteArray`. |
| `Framing.lean` | One body delimiter: `Content-Length` or `Transfer-Encoding: chunked`. |
| `Roundtrip.lean` | `parseResponse` and `parse_serialize`. |
| `Loop.lean` | The TCP read loop. It has no framing policy of its own. |
| `Server.lean` | Cleartext accept loop. One `Std.Mutex` around application state. |

Named statuses: `Status.ok` (200), `badRequest` (400), `unauthorized` (401), `notFound` (404), `methodNotAllowed` (405), `conflict` (409). `Status.of?` builds any other three-digit code whose phrase passes `phraseOk`.

`Request.get` and `Request.post` build the two common requests. `Response.ok` is `200` with the given body. `Target.root` is `/`.

## The parser

`ParseResult α` is the three-way result used inside the parser and for responses: `done value`, `needMore`, or `error reason`. The request entry point reports how many bytes it consumed, because a connection can hold a pipelined tail:

```lean
inductive ReqParse where
  | done (request : Request) (consumed : Nat)
  | needMore
  | error (reason : String)

def parseRequest (bytes : ByteArray) : ReqParse
```

`consumed` is the length of the shortest prefix that is already `done`. `parseRequest` returns one of these for every buffer.

- `needMore` means the buffer ends before a complete request or a definite failure. Appending bytes can still succeed.
- `error` means the buffer is already outside the grammar this codec accepts. Appending bytes does not change that.
- `done req n` is one complete request. `n` is the number of bytes it consumed. Bytes after `n` are a pipelined tail.

A body is delimited by `Content-Length` or by `Transfer-Encoding: chunked`. With neither, the body is empty. Both together are rejected. Methods are the five in `Method`. The target is origin-form. Obs-text and obs-fold are outside the grammar.

```lean
theorem parseRequest_empty :
    parseRequest ByteArray.empty = .needMore

theorem parseRequest_sound (bytes) (req) (n)
    (h : parseRequest bytes = .done req n) :
    ∃ wire rest, bytes.toList = wire ++ rest ∧ requestGrammar wire req

theorem parseRequest_oneFraming … 
    -- a done request does not use both delimiters

theorem parseRequest_consumed …
    -- n is the shortest prefix that parses as done req;
    -- every shorter prefix is needMore

theorem parseRequest_prefix (pre post) :
    -- a cut-off buffer is needMore, or its answer agrees with the full buffer

theorem parseRequest_chunks (chunks) (k) :
    -- the same fact for every split of a concatenation into chunks
```

`parseRequest_prefix` and `parseRequest_chunks` are the property a TCP server needs: the answer does not depend on how the bytes were split across reads.

## Responses

`serializeResponse` writes the status line, the header block, the blank line, and the body bytes as stored. `parseResponse` reads a buffer that codec wrote.

```lean
theorem parse_serialize (resp : Response) :
    parseResponse (serializeResponse resp) = .done resp
```

`Framing.apply` drops any framing headers already present and installs exactly one.

```lean
inductive Framing where
  | contentLength
  | chunked

theorem apply_oneFraming (framing) (headers) (body) :
    -- Content-Length is absent, or Transfer-Encoding is absent
```

## The read loop

Each `recv` is one chunk. The loop appends the chunk and calls `parseRequest`. It does not read `Content-Length` or chunk size on its own. Prefix-consistency of the parser is what makes that safe.

```lean
inductive Read where
  | done (request : Request) (tail : ByteArray)
  | needMore
  | error (reason : String)

def readRequest (chunks : List ByteArray) : Read
def poll (buf : ByteArray) : Read
```

`poll` is the parse of the bytes already read. `needMore` asks for the next `recv`.

```lean
theorem poll_spec (buf) :
    -- needMore, error, and done each match parseRequest,
    -- and on done the tail is buf dropped by n

theorem readRequest_tail …
    -- a done loop keeps the bytes of the concatenation after n

theorem readRequest_chunks (chunks) (k) :
    -- a cut after k chunks is needMore, an error that the full loop reports,
    -- or the same request with the tail of the full concatenation
```

## The server

`listen` binds a TCP socket, listens, prints the bound address, and accepts until the process stops.

```lean
def loopback (port : UInt16) : SocketAddress   -- 127.0.0.1
def listen {S} (app : App S) (addr : SocketAddress) : IO Unit
```

One `Std.Mutex` holds the application state. Each `step` runs alone. The connection loop is:

1. `poll` the buffer.
2. `needMore` and the buffer is still under `maxPending` (1 MiB): `recv` up to `recvChunk` (16 KiB) and append.
3. `needMore` at the limit, or a chunk that would pass it: `400` with `request too large`, then close.
4. `error`, or EOF with a non-empty buffer: `400` with `bad request`, then close.
5. `done`: run `app.step`, write `onWire`, keep the tail as the next buffer.

`onWire` is `serializeResponse` for `GET`, `POST`, `PUT`, and `DELETE`. For `HEAD` it is `responseHead`, so the body is not written. `Connection: close` (case-folded, comma-separated) appends `Connection: close` and ends the connection after that response.

TLS, HTTP/2, HTTP/3, and a client stay outside this layer.

`serve` in `Web/App.lean` is the pure counterpart used by proofs: it parses each buffer, runs the app, and serializes each response. The socket loop is the `IO` program that calls the same parser and the same serializer. See [Applications](application.md).
