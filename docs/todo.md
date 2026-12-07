# Todo

`lake exe web` serves `Todo.todo`. The state is a `Catalog`. It starts as an empty `todos` relvar. Each step is one match of `todoResources`, and a miss leaves the catalog as it is.

`Todo.lean` imports `Todo.Impl` and `Todo.Proof`. `Todo/Impl.lean` imports the running code. `Todo/Proof.lean` imports the theorems. A file in the proof layer states what a handler returns and does not unfold the handler.

## Modules

| File | Role |
| --- | --- |
| `Todo/Db.lean` | Codecs, relvars, and the queries a command assigns. |
| `Todo/Logic.lean` | Commands. Each one takes a decoded value and returns the next catalog and a `Verdict`. |
| `Todo/Html.lean` | Pages. |
| `Todo/Json.lean` | Documents for the `/api` routes. |
| `Todo/Http.lean` | Paths, resources, `serve`, and `todo : App Catalog`. |
| `Todo/ProofDb.lean` | What a command stores. |
| `Todo/ProofLogic.lean` | The verdict for a decoded value. |
| `Todo/ProofHtml.lean` | The pages. |
| `Todo/ProofAct.lean` | `handlerCat`: the catalog each handler returns. |
| `Todo/ProofHttp.lean` | Paths, the JSON routes, and the `App`. |
| `Todo/ProofStep.lean` | `stepRows`: the rows of one step, for the page-file layer. |
| `Todo/ProofFile.lean` | The page file after init, one step, and a run. |

`Web/Todo.lean` is an earlier list-shaped application inside the framework. The executable uses `Todo.todo`.

## State

```lean
structure Task where
  title : String
  done : Bool
```

`done` starts false and is only ever set true. Two public relvars:

| Name | Row | Relvar |
| --- | --- | --- |
| `todos` | `Nat × Task` | `todosVar` |
| `tags` | `Nat × String` | `tagsVar` |

`taskCodec`, `rowCodec`, and `tagCodec` are the `Codec`s. `todosRel` and `tagsRel` are the live queries (`Relvar.query`).

`addQuery` inserts one open row whose id is one past every id still stored. `markQuery` sets id `i` done when that row is still open. `dropQuery` deletes id `i` and leaves every other id. `addTagQuery` and `removeTagQuery` write a tag only when the items relvar has exactly one row at `i`. `dropTagsOf` drops the tags of `i` under the same condition.

Accounts, sessions, and private items are further relvars in the same catalog. A command names them. A handler does not.

## Commands

A command assigns one relational expression. The catalog evaluates it. The command takes the decoded title, tag name, or index. It does not see a request, a response, a path, a status, or a page.

```lean
inductive Verdict where
  | accept    -- stored
  | invalid   -- the decoded value was absent
  | absent    -- the index is not one stored row
  | taken     -- the account name is already stored
  | unsigned  -- there is no single signed-in name
```

`postTitle`, `putTodo`, `dropTodo`, `postName`, and `dropName` are the public-list commands. `openAccount` and `openSession` take a decoded name and check string. `postPrivate`, `putPrivate`, and `dropPrivate` are the signed-in user's items. `postPublish` moves one private item onto the public list. `postConceal` moves one public item onto that user's private list.

`putTodo` runs `markTodo` and then reports `absent` when `i` was not one row. The same shape holds for `dropTodo`: the write is `deleteTodo`, and the verdict reads the catalog from before the write.

## HTTP

`serve` is `dispatchResourcesOr todoResources missed`. `missed` returns the catalog unchanged and a `404` page of the current list. `todo.step` is `serve`. `todo.init` is `todoInit`.

HTML routes answer with `htmlVerdict`. `accept` is 200, `invalid` is 400, `absent` is 404, `taken` is 409, and `unsigned` is 401. JSON routes answer with `jsonVerdict`: an `accept` is the document, and the other verdicts are `{"message": …}` via `errorJson`.

Resources are tried in this order. `HEAD` uses the `GET` handler.

| Path | Methods | State |
| --- | --- | --- |
| `/todos` | `GET`, `HEAD`, `POST` | `POST` body is the title bytes. |
| `/todos/<i>` | `GET`, `HEAD`, `PUT`, `DELETE` | `PUT` marks `i` done. `DELETE` drops `i` and its tags. |
| `/todos/<i>/tags` | `GET`, `HEAD`, `POST`, `DELETE` | The tag name is the body. A missing item is `absent` before the body is read. |
| `/api/todos` | `GET`, `HEAD`, `POST` | `POST` body is `{"title": …}`. |
| `/api/todos/<i>` | `GET`, `HEAD`, `PUT`, `DELETE` | `PUT` ignores the body and runs `putTodo`. |
| `/api/todos/<i>/tags` | `GET`, `HEAD`, `POST`, `DELETE` | Body is `{"name": …}`. |
| `/api/users` | `POST` | `{"name","secret"}`. The reply names the account and omits the secret. |
| `/api/session` | `POST` | A matching account replaces the session with that name. |
| `/api/private` | `GET`, `HEAD`, `POST` | Rows of the signed-in user. No session is `unsigned` and writes nothing. The owner is the session, not the body. |
| `/api/private/<i>` | `PUT`, `DELETE` | `putPrivate` and `dropPrivate`. |
| `/api/private/<i>/public` | `POST` | `postPublish`. The body is ignored. |
| `/api/todos/<i>/private` | `PUT` | `postConceal`. The body is ignored. |

The index in a path is a `Nat` capture (`Path.nat`). `onPath .put todoItemPath (0, ()) ByteArray.empty` is the request whose target is `/todos/0`.

JSON bodies are built in `Todo/Json.lean`: `rowJson`, `rowsJson`, `tagsJson`, `titleJson`, `nameJson`, `credJson`, `userJson`, `errorJson`. Readers are `titleOf`, `nameOf`, and `credOf`. They return `Option`, and the command's `invalid` verdict is how a missing field stays out of the catalog.

## Proofs

The split is the one in [Applications](application.md).

`ProofDb` states the rows a storage command writes. `ProofLogic` states the verdict. `ProofAct` packages one equation per handler in `handlerCat`, including `missed`, so `ProofHttp` can talk about `todo.step` by naming the handler. `ProofStep` packages `stepRows` for the page-file layer. `ProofFile` is the page file after `init`, after one step, and after `run`.

A read handler (`listGet`, `itemGet`, `tagGet`, and their JSON twins, plus `jsonPrivateGet`) returns the catalog it was given. A write handler returns the catalog of the command it calls. Those are the equations `handlerCat` holds.
