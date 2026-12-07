# web

Server-side Lean 4 library. An application imports `Web` and inherits the theorems. The HTML kernel, the HTTP/1.1 codec, and the application trace are the proved core. The kernel and the codec meet at the response on the wire. A specification is a theorem about the trace.

Lean 4.35.0 (`lean-toolchain`). The executable is the todo application.

```sh
lake build
lake exe web          # 127.0.0.1:8080
lake exe web 8080
```

`lake exe web` binds cleartext HTTP/1.1 on `127.0.0.1` and prints `listening on http://…` after the socket is listening. The port is the first argument, or `8080`.

Two libraries:

| Library | Root | Role |
| --- | --- | --- |
| `Web` | `Web.lean` | The framework. |
| `Todo` | `Todo.lean` | The example application and its proofs. |

`TODO.md` is the property checklist, in the order the proofs were written. The documents below describe the library as it stands.

## Documents

| Document | What it covers |
| --- | --- |
| [HTML kernel](docs/html.md) | `Html`, escaping, `render`, content models, the body on the wire. |
| [HTTP/1.1](docs/http.md) | Types, the total parser, framing, the read loop, the cleartext server. |
| [Routing](docs/routing.md) | Typed paths, resources, forms, query strings, JSON. |
| [Applications](docs/application.md) | `App`, `run`, induction, `Idempotent`, `ReadsPosted`, `served_trace`. |
| [Persistence](docs/persist.md) | Codecs, `Seq`, the edit log, the relational store, the page file. |
| [Todo](docs/todo.md) | The application `lake exe web` serves, and where its proofs live. |

## What an application inherits

1. User text stays raw in the `Html` tree. `render` is the only producer of HTML bytes, and `escapeText` removes raw markup before those bytes exist.
2. A `done` parse of a request is a message of the grammar this codec accepts, and the answer agrees for every split of the same bytes.
3. `htmlResponse` puts `render page` on the wire with `Content-Type: text/html; charset=utf-8` and a `Content-Length` of that UTF-8 size.
4. A link is a value of a path type. Filling the path and matching it returns the same parameters.
5. A form page and its `POST` handler share one schema. The hidden anti-forgery field is present exactly when the handler requires it.
6. A predicate preserved by one `step` holds of the state after `run`. `served_trace` says that run is what the socket saw.

`App` does not assume idempotence or that a `GET` reads a posted body. Those are propositions an application proves about its own `step`. `Web.store` is the example that proves both.

## Layout

```
Web/Html.lean  Escape.lean  Render.lean  Content.lean   HTML kernel
Web/Http/                                                  HTTP/1.1 codec and server
Web/Handler.lean  Router.lean  Form.lean  Query.lean  Json.lean
Web/App.lean                                                   trace
Web/Persist/  Web/Seq.lean                                     storage
Todo/                                                          example application
Main.lean                                                      lake exe web
```
