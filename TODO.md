# Proved web framework

Server-side Lean 4 library. An application imports it and inherits the theorems. The HTML kernel, the HTTP/1.1 codec, and the application trace are the proved core. The kernel and the codec meet at the response on the wire. A specification is a theorem about the trace.

Lean 4.35. The HTML kernel is in place, and `lake exe web` prints the escaped example page.

## 1. HTML kernel

A page is an inductive value. The only way to produce HTML bytes is `render`. User text stays raw in the tree and is escaped at render time.

- [x] `Web/Html.lean` — `Tag`, `Attr`, `Html`. Tags: `html`, `head`, `body`, `h1`, `p`, `a`.
- [x] `Web/Escape.lean` — `escapeText`, `escapeAttr`, and `escapeText_no_markup` (`SafeText`: no `<` or `>`, and `&` only inside `&lt;`, `&gt;`, or `&amp;`).
- [x] `Web/Render.lean` — `render` and `render_wellFormed`.
- [x] One example page in `Main.lean` that renders a user string `<script>alert(1)</script>` and prints the escaped page.
- [x] Every definition stays computable, so `lake exe web` runs the page.

`Html` makes balanced tags true by construction. The theorem is about the string that leaves the process: escaping, attribute quoting, and a well-formedness predicate on that string.

```lean
inductive Html where
  | text : String → Html
  | el   : Tag → List Attr → List Html → Html

def escapeText (s : String) : String := …

theorem escapeText_no_markup (s : String) :
    ∀ c ∈ (escapeText s).toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '&' := …

def render (h : Html) : String := …

theorem render_wellFormed (h : Html) : WellFormed (render h) := …
```

## 2. HTTP/1.1 codec

Lean 4.35 ships `Std.Http`: methods, statuses, headers, URIs, request and response types, an HTTP/1.1 parser and writer, and an async server. That code runs. Across the whole module there are eight theorems, all about characters, case, and header-name equality. None of them says that parsing a request line, a header block, or a chunked body is correct, or that the result is the same no matter how the bytes were split across reads. In October 2026 a valid chunked request was accepted or rejected according to that split (`leanprover/lean4` #15840, fixed by #15841). The parsers are also `partial` in places, which blocks statements about every input.

This framework carries its own total HTTP/1.1 codec, and the proofs are about the functions it runs. Reference is RFC 9110 and RFC 9112. `Std.Http` is the shape to stay compatible with, and the executable behavior to check against.

### Types

- [x] `Web/Http/Method.lean` — method, with `GET`, `HEAD`, `POST` as the ones the first apps use.
- [x] `Web/Http/Status.lean` — three-digit status and reason phrase.
- [x] `Web/Http/Headers.lean` — header name and field value. Names compare case-insensitively.
- [x] `Web/Http/Target.lean` — origin-form request target (`path` and optional query).
- [x] `Web/Http/Message.lean` — `Request` and `Response`. A body is a `ByteArray`.

### Codec

- [x] `Web/Http/Parse.lean` — `parseRequest : ByteArray → ParseResult Request`. `ParseResult` is `done`, `needMore`, or `error`. The function is total.
- [x] `Web/Http/Serialize.lean` — `serializeResponse : Response → ByteArray`.
- [x] Framing for `Content-Length` and for `Transfer-Encoding: chunked`.

### Theorems

- [x] Round-trip: `parse (serialize resp) = .done resp` for every response this codec builds.
- [x] Soundness: a `done` parse is a message of the RFC 9112 grammar.
- [x] Prefix-consistency: for every way of splitting a byte string into chunks, the parser agrees. A cut-off input is `needMore` or a final answer, and that answer agrees with parsing the concatenation. This is the property the stdlib server failed.
- [x] One framing: a message does not use both `Content-Length` and `Transfer-Encoding: chunked` as the body length.

### Server loop

- [x] The TCP read loop concatenates chunks and calls `parseRequest`. It has no framing policy of its own. Prefix-consistency is what makes the loop safe.
- [x] `done` reports how many bytes `parseRequest` consumed, so the read loop can keep a pipelined tail.
- [x] TLS, HTTP/2, HTTP/3, and a client stay outside this layer.

## 3. Response on the wire

- [x] An HTML handler returns `Html`. Status and headers wrap the rendered body.
- [x] `Content-Type` is `text/html; charset=utf-8`.
- [x] `Content-Length` equals `(render page).utf8ByteSize`.
- [x] The body bytes are `render page`, so `render_wellFormed` and `escapeText_no_markup` apply to what goes on the wire.

## 4. Router

- [x] A route is a typed path plus `Params → Html`.
- [x] A link is a value of that same path type, so it cannot name a missing route or pass the wrong arguments.
- [x] A handler of the wrong arity or the wrong parameter type does not compile.

## 5. Forms

- [x] A form's fields and its `POST` handler share one schema.
- [x] A page emits an anti-forgery field exactly when the handler requires one.

## 6. Application proofs

An application is a pure transition system on `Request` and `Response`. A specification is any proposition about `step` and `run`. `Idempotent` and `ReadsPosted` are two such propositions. The framework proves the induction principle, and that a trace is what the socket does. It does not assume either proposition.

```lean
structure App (S : Type) where
  init : S
  step : Request → S → S × Response

def run (app : App S) (s : S) : List Request → S × List Response

def Idempotent (app : App S) (m : Method) : Prop :=
  ∀ s req, req.method = m →
    (app.step req (app.step req s).1).1 = (app.step req s).1

def ReadsPosted (app : App S) (post : ByteArray → Request) (get : Request) : Prop :=
  ∀ s data,
    let (s1, _) := app.step (post data) s
    (app.step get s1).2.body = data
```

- [x] `PUT` on `Web.Http.Method`, with the same case-sensitive round-trip as `GET`, `HEAD`, and `POST`.
- [x] `Web/App.lean` — `App S` with `init` and `step : Request → S → S × Response`.
- [x] `run : App S → S → List Request → S × List Response`.
- [x] `run_ind`: a predicate preserved by one step holds of a whole run.
- [x] `Idempotent app m`: the state after two identical requests of method `m` equals the state after one.
- [x] `ReadsPosted app post get`: the body of `get` after `post data` is `data`.
- [x] One example app that proves `Idempotent` for its `PUT` and `ReadsPosted` for its POST-then-GET.
- [x] `served_trace`: each request in a run is a `done` parse, and each response's bytes are `serializeResponse` of the response in the trace. Depends on the codec theorems.

## Later

- [x] Content models: which children a tag may have. A type-level refinement of `Html`, after `render_wellFormed`.

## Property order

In the order to prove them. The injection, markup, link, and form properties are the Ur/Web list. The parse and wire properties are the HTTP layer. The trace properties are the application layer.

1. No code injection (HTML kernel).
2. Well-formed HTML (HTML kernel).
3. A parsed request is the message the bytes denote, for every TCP split (HTTP codec).
4. The bytes on the wire are the rendered page (response on the wire).
5. No dead internal links (router).
6. Forms that match their handlers (forms).
7. A trace property of `step` holds of the bytes on the socket (application proofs).
