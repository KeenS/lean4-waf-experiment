# Applications

An application is a pure transition system on `Request` and `Response`. The socket loop in `Web/Http/Server.lean` is the `IO` program that feeds that system. A specification is a proposition about `step`. The framework proves the induction principle and that a trace is what the socket does. It does not assume the application's own propositions.

Module: `Web/App.lean`.

## The step

```lean
structure App (S : Type) where
  init : S
  step : Request → S → S × Response

def run {S} (app : App S) (s : S) : List Request → S × List Response
```

`run` applies `step` in order and keeps each response. The result is the final state and the response list.

```lean
theorem run_append (app) (s) (xs ys) :
    run app s (xs ++ ys) =
      let (s1, r1) := run app s xs
      let (s2, r2) := run app s1 ys
      (s2, r1 ++ r2)
```

`run_ind` lifts a predicate preserved by one step to the state after a whole run.

```lean
theorem run_ind (app) (P : S → Prop)
    (hstep : ∀ req s, P s → P (app.step req s).1)
    (s) (hs : P s) (reqs) :
    P (run app s reqs).1
```

`run_ind_side` is the same induction when the step also needs a side condition `Q` on the state that step produces. `Q` is assumed of every prefix of the request list, including the empty prefix.

A handler written against `Resource` returns `S × Response`, which is the pair `step` needs. The usual `step` is `dispatchResourcesOr table fallback`.

```lean
def app : App S where
  init := …
  step := dispatchResourcesOr table fallback
```

`fallback` is the response when no resource matches. In the todo application it leaves the state as it is and answers `404`.

## Two propositions

These are definitions, not assumptions. An application proves them for the methods it cares about, or it does not.

```lean
def Idempotent (app : App S) (m : Method) : Prop :=
  ∀ s req, req.method = m →
    (app.step req (app.step req s).1).1 = (app.step req s).1

def ReadsPosted (app : App S) (post : ByteArray → Request) (get : Request) : Prop :=
  ∀ s data,
    let (s1, _) := app.step (post data) s
    (app.step get s1).2.body = data
```

`Idempotent app m` says two identical requests of method `m` leave the same state as one. `ReadsPosted` says the body of `get` after `post data` is `data`.

`Web.store` is the worked example. Its state is one `ByteArray`. `POST` and `PUT` store the request body and answer `200` with an empty body. `GET`, `HEAD`, and `DELETE` answer `200` with the stored bytes.

```lean
theorem store_put_idempotent : Idempotent store .put
theorem store_readsPosted (target : Target) :
    ReadsPosted store (fun data => Request.post target data) (Request.get target)
```

## From buffers to a trace

`serve` is the pure server. It parses every buffer with `parseRequest`. A buffer that is not `done` rejects the whole run. Otherwise it runs the app from `s` and serializes each response.

```lean
def serve {S} (app : App S) (s : S) (bufs : List ByteArray) :
    Option (S × List Request × List Response × List ByteArray)
```

```lean
theorem served_trace (app) (s) (bufs) (s') (reqs) (resps) (wires)
    (h : serve app s bufs = some (s', reqs, resps, wires)) :
    run app s reqs = (s', resps) ∧
      wires = resps.map serializeResponse ∧
        RequestsDone bufs reqs ∧
          RequestsSound bufs reqs ∧
            ∀ resp ∈ resps, parseResponse (serializeResponse resp) = .done resp
```

`RequestsDone` says each buffer is a `done` parse of the request beside it. `RequestsSound` says that parse is the RFC 9112 message the grammar assigns to the request (`parseRequest_sound`). The last conjunct is `parse_serialize` on every response in the trace.

So a property proved of `step` by `run_ind` is a property of the bytes `serve` would write, for every list of buffers the parser accepts.

## A small application

State is a list of titles. `POST /todos` with a UTF-8 body appends one open item and answers with the rendered list. `GET /todos` and `HEAD /todos` render the list and leave it. Anything else is `404` and leaves the list.

```lean
import Web

open Web
open Web.Http

def todosPath : Path Unit :=
  .lit "todos" (by native_decide) .root

def page (rows : List String) : Html :=
  .el .body [] (rows.map fun t => .el .p [] [.text t])

def onGet : Act (List String) Unit := fun _ _ rows =>
  (rows, htmlResponse Status.ok [] (page rows))

def onPost : Act (List String) Unit := fun _ req rows =>
  match String.fromUTF8? req.body with
  | none => (rows, htmlResponse Status.badRequest [] (page rows))
  | some title =>
    let rows := rows ++ [title]
    (rows, htmlResponse Status.ok [] (page rows))

def todos : Resource (List String) Unit where
  path := todosPath
  get := some onGet
  post := some onPost

def missed (req : Request) (rows : List String) : List String × Response :=
  (rows, htmlResponse Status.notFound [] (page rows))

def app : App (List String) where
  init := []
  step := dispatchResourcesOr (.cons todos .nil) missed
```

`htmlResponse` is what puts `render` on the wire, so `render_wellFormed` and `escapeText_no_markup` apply to a title that contains `<` or `&`. `dispatch_at` and `onPath_match` are how a proof talks about `POST /todos` without rebuilding the path parser: build the request with `onPath .post todosPath () body`.

To serve it, replace `Todo.todo` in `Main.lean`:

```lean
def main (args : List String) : IO Unit := do
  let port ← parsePort args
  Web.Http.listen app (Web.Http.loopback port)
```

The loop is the one in [HTTP/1.1](http.md). Proofs stay on `app.step` and `run`, then `served_trace` moves them onto the bytes.

## Where to put a theorem

Prove the fact on the command that changes state, then lift it.

1. The state change is a function `S → S` that does not see `Request`. The todo commands in `Todo/Logic.lean` are this layer.
2. Each handler returns that command's state. A structure with one field per handler, like `Todo.HandlerCat`, packages the equations so later files do not unfold every handler.
3. `run_ind` (or `run_ind_side`) moves a one-step fact to a list of requests.
4. `served_trace` moves the run onto parsed buffers and serialized responses.

`Web/One.lean` holds the small lemmas those lifts use: `onlyOne` for a one-row list, `branch` for an `Option`, and the `view_*` theorems that say a view is unchanged when every element keeps it.
