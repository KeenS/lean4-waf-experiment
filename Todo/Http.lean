/-
Paths and the todo `App`.

A request matches one `Resource`. The handler receives the catalog and the
parsed index. It decodes the body and asks `Todo.Logic` for the next catalog
and a `Verdict`, then reads the catalog for the page in `Todo.Html` or the
document in `Todo.Json`. `accept` is 200, `invalid` is 400, `absent` is
404, `taken` is 409, and `unsigned` is 401. `HEAD` uses the `GET` handler.
Handlers do not read the path string.

HTML paths are `/todos`, `/todos/<i>`, and `/todos/<i>/tags`.
JSON paths are `/api/todos`, `/api/todos/<i>`, `/api/todos/<i>/tags`,
`/api/users`, `/api/session`, `/api/private`, `/api/private/<i>`,
`/api/private/<i>/public`, and `/api/todos/<i>/private`.
The HTML resources come first. A JSON body on an HTML path is the title text.
Public todos stay on `/todos` and `/api/todos`. Private todos are the signed-in user's rows.
`POST /api/private/<i>/public` and `PUT /api/todos/<i>/private` move one item between those lists.
-/

import Todo.Db
import Todo.Html
import Todo.Json
import Todo.Logic
import Web.App
import Web.Handler
import Web.Json
import Web.Persist
import Web.Router

namespace Todo

open Web
open Web.Http
open Web.Rel

/-- `accept` is 200, `invalid` is 400, `absent` is 404, `taken` is 409, and `unsigned` is 401. -/
def verdictStatus : Verdict → Status
  | .accept => Status.ok
  | .invalid => Status.badRequest
  | .absent => Status.notFound
  | .taken => Status.conflict
  | .unsigned => Status.unauthorized

/-- One HTML page for a verdict. -/
def htmlVerdict (v : Verdict) (page : Html) : Response :=
  htmlResponse (verdictStatus v) [] page

/-- One JSON document for a verdict. The other verdicts are error objects. -/
def jsonVerdict (v : Verdict) (doc : Json) : Response :=
  jsonResponse (verdictStatus v) []
    (match v with
      | .accept => doc
      | .invalid => errorJson "bad request"
      | .absent => errorJson "not found"
      | .taken => errorJson "taken"
      | .unsigned => errorJson "unauthorized")

/-- The response for `POST /todos`. Invalid UTF-8 does not reach the command. -/
def postStep (cat : Catalog) (body : ByteArray) : Catalog × Response :=
  let step := postTitle cat (String.fromUTF8? body)
  (step.1, htmlVerdict step.2 (todoPage (tasksOf (storedTodos step.1))))

/-- `GET /todos/<i>` renders that loaded row and leaves it in place. -/
def readOne (i : Nat) (rows : List (Nat × Task)) : List (Nat × Task) × Response :=
  match foundItem i rows with
  | some t => (rows, htmlResponse Status.ok [] (todoPage [t]))
  | none => (rows, htmlResponse Status.notFound [] (todoPage (tasksOf rows)))

/-- `PUT /todos/<i>`. The catalog write is `putTodo`. A missing index keeps the old page. -/
def markDone (i : Nat) (cat : Catalog) : Catalog × Response :=
  let step := putTodo cat i
  (step.1,
    match step.2 with
    | .accept => htmlVerdict .accept (todoPage (tasksOf (storedTodos step.1)))
    | v => htmlVerdict v (todoPage (tasksOf (storedTodos cat))))

/-- `DELETE /todos/<i>`. The catalog write is `dropTodo`. A missing index keeps the old page. -/
def deleteItem (i : Nat) (cat : Catalog) : Catalog × Response :=
  let step := dropTodo cat i
  (step.1,
    match step.2 with
    | .accept => htmlVerdict .accept (todoPage (tasksOf (storedTodos step.1)))
    | v => htmlVerdict v (todoPage (tasksOf (storedTodos cat))))

private theorem todosOk : segOk "todos" = true := by native_decide

/-- `GET`, `HEAD`, and `POST /todos`. -/
def todoListPath : Path Unit :=
  .lit "todos" todosOk .root

/-- `GET`, `HEAD`, `PUT`, and `DELETE /todos/<i>`. The framework parses `i` as a `Nat`. -/
def todoItemPath : Path (Nat × Unit) :=
  .lit "todos" todosOk (.nat "i" .root)

private theorem tagsOk : segOk "tags" = true := by native_decide

/-- `GET`, `HEAD`, `POST`, and `DELETE /todos/<i>/tags`. The framework parses `i`. -/
def tagPath : Path (Nat × Unit) :=
  .lit "todos" todosOk (.nat "i" (.lit "tags" tagsOk .root))

private theorem apiOk : segOk "api" = true := by native_decide

/-- `GET`, `HEAD`, and `POST /api/todos`. -/
def apiListPath : Path Unit :=
  .lit "api" apiOk todoListPath

/-- `GET`, `HEAD`, `PUT`, and `DELETE /api/todos/<i>`. The index stays in the path. -/
def apiItemPath : Path (Nat × Unit) :=
  .lit "api" apiOk todoItemPath

/-- `GET`, `HEAD`, `POST`, and `DELETE /api/todos/<i>/tags`. -/
def apiTagPath : Path (Nat × Unit) :=
  .lit "api" apiOk tagPath

private theorem usersOk : segOk "users" = true := by native_decide

/-- `POST /api/users`. -/
def userPath : Path Unit :=
  .lit "api" apiOk (.lit "users" usersOk .root)

private theorem sessionOk : segOk "session" = true := by native_decide

/-- `POST /api/session`. -/
def sessionPath : Path Unit :=
  .lit "api" apiOk (.lit "session" sessionOk .root)

private theorem privateOk : segOk "private" = true := by native_decide

/-- `GET`, `HEAD`, and `POST /api/private`. The rows are the signed-in user's. -/
def privateListPath : Path Unit :=
  .lit "api" apiOk (.lit "private" privateOk .root)

/-- `PUT` and `DELETE /api/private/<i>`. The index is that user's index. -/
def privateItemPath : Path (Nat × Unit) :=
  .lit "api" apiOk (.lit "private" privateOk (.nat "i" .root))

private theorem publicOk : segOk "public" = true := by native_decide

/-- `POST /api/private/<i>/public`. The signed-in user's item `i` joins the public list. -/
def publishPath : Path (Nat × Unit) :=
  .lit "api" apiOk (.lit "private" privateOk (.nat "i" (.lit "public" publicOk .root)))

/-- `PUT /api/todos/<i>/private`. Public item `i` joins the signed-in user's private list. -/
def concealPath : Path (Nat × Unit) :=
  .lit "api" apiOk (.lit "todos" todosOk (.nat "i" (.lit "private" privateOk .root)))

/-- No resource matched. The catalog stays as it is. -/
def missed (_req : Request) (cat : Catalog) : Catalog × Response :=
  (cat, htmlResponse Status.notFound [] (todoPage (tasksOf (storedTodos cat))))

/-- `GET` or `HEAD /todos/<i>/tags`. -/
def tagAnswer (i : Nat) (cat : Catalog) : Response :=
  match foundItem i (storedTodos cat) with
  | none =>
    htmlResponse Status.notFound [] (viewPage (storedTodos cat) (readTags cat))
  | some t =>
    htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat)))

def listGet (_ : Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  (cat, htmlResponse Status.ok [] (viewPage (storedTodos cat) (readTags cat)))

def listPost (_ : Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  postStep cat req.body

def itemGet (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  match foundItem p.1 (storedTodos cat) with
  | some t =>
    (cat, htmlResponse Status.ok [] (onePage t (tagsFor p.1 (readTags cat))))
  | none =>
    (cat, htmlResponse Status.notFound [] (todoPage (tasksOf (storedTodos cat))))

def itemPut (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  markDone p.1 cat

def itemDelete (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  deleteItem p.1 cat

def tagGet (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  (cat, tagAnswer p.1 cat)

def tagPost (p : Nat × Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  let step := postName cat p.1 (String.fromUTF8? req.body)
  (step.1, htmlVerdict step.2 (viewPage (storedTodos step.1) (readTags step.1)))

def tagDelete (p : Nat × Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  let step := dropName cat p.1 (String.fromUTF8? req.body)
  (step.1, htmlVerdict step.2 (viewPage (storedTodos step.1) (readTags step.1)))

/-- `GET` or `HEAD /api/todos`. The catalog stays. -/
def jsonListGet (_ : Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  (cat, jsonResponse Status.ok [] (rowsJson (storedTodos cat) (readTags cat)))

/-- `POST /api/todos`. The body is `{"title": ...}`. Anything else does not reach the command. -/
def jsonListPost (_ : Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  let step := postTitle cat (req.readJson >>= titleOf)
  (step.1, jsonVerdict step.2 (rowsJson (storedTodos step.1) (readTags step.1)))

/-- `GET` or `HEAD /api/todos/<i>`. -/
def jsonItemGet (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  match foundItem p.1 (storedTodos cat) with
  | some t =>
    (cat, jsonResponse Status.ok [] (rowJson (p.1, t) (tagsFor p.1 (readTags cat))))
  | none =>
    (cat, jsonResponse Status.notFound [] (errorJson "not found"))

/-- `PUT /api/todos/<i>`. The body is ignored. The catalog write is `putTodo`. -/
def jsonItemPut (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  let step := putTodo cat p.1
  (step.1, jsonVerdict step.2 (rowsJson (storedTodos step.1) (readTags step.1)))

/-- `DELETE /api/todos/<i>`. The catalog write is `dropTodo`. -/
def jsonItemDelete (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  let step := dropTodo cat p.1
  (step.1, jsonVerdict step.2 (rowsJson (storedTodos step.1) (readTags step.1)))

/-- `GET` or `HEAD /api/todos/<i>/tags`. -/
def jsonTagGet (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  match foundItem p.1 (storedTodos cat) with
  | none => (cat, jsonResponse Status.notFound [] (errorJson "not found"))
  | some _ =>
    (cat, jsonResponse Status.ok [] (tagsJson (tagsFor p.1 (readTags cat))))

/-- `POST /api/todos/<i>/tags`. A missing item is `absent` before the body is read. -/
def jsonTagPost (p : Nat × Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  let step := postName cat p.1 (req.readJson >>= nameOf)
  (step.1, jsonVerdict step.2 (tagsJson (tagsFor p.1 (readTags step.1))))

/-- `DELETE /api/todos/<i>/tags`. A missing item is `absent` before the body is read. -/
def jsonTagDelete (p : Nat × Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  let step := dropName cat p.1 (req.readJson >>= nameOf)
  (step.1, jsonVerdict step.2 (tagsJson (tagsFor p.1 (readTags step.1))))

/-- `POST /api/users`. The body is `{"name","secret"}`. The reply names the account and omits the secret. -/
def jsonSignUp (_ : Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  let cred := req.readJson >>= credOf
  let step := openAccount cat cred
  let doc :=
    match cred with
    | some (name, _) => userJson name
    | none => userJson ""
  (step.1, jsonVerdict step.2 doc)

/-- `POST /api/session`. A matching account replaces the session with that name. -/
def jsonSignIn (_ : Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  let cred := req.readJson >>= credOf
  let step := openSession cat cred
  let doc :=
    match cred with
    | some (name, _) => userJson name
    | none => userJson ""
  (step.1, jsonVerdict step.2 doc)

/-- The signed-in user's private rows. No session answers `unsigned` and writes nothing. -/
def privateRows (cat : Catalog) : List (Nat × Task) :=
  match signed cat with
  | some name => mine name (readPrivate cat)
  | none => []

/-- `GET` or `HEAD /api/private`. The catalog stays. -/
def jsonPrivateGet (_ : Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  match signed cat with
  | none => (cat, jsonVerdict .unsigned (rowsJson [] []))
  | some name =>
    (cat, jsonResponse Status.ok [] (rowsJson (mine name (readPrivate cat)) []))

/-- `POST /api/private`. The body is `{"title": ...}`. The owner is the session, not the body. -/
def jsonPrivatePost (_ : Unit) (req : Request) (cat : Catalog) : Catalog × Response :=
  let step := postPrivate cat (req.readJson >>= titleOf)
  (step.1, jsonVerdict step.2 (rowsJson (privateRows step.1) []))

/-- `PUT /api/private/<i>`. The catalog write is `putPrivate`. -/
def jsonPrivatePut (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  let step := putPrivate cat p.1
  (step.1, jsonVerdict step.2 (rowsJson (privateRows step.1) []))

/-- `DELETE /api/private/<i>`. The catalog write is `dropPrivate`. -/
def jsonPrivateDelete (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  let step := dropPrivate cat p.1
  (step.1, jsonVerdict step.2 (rowsJson (privateRows step.1) []))

/-- `POST /api/private/<i>/public`. The body is ignored. The catalog write is `postPublish`. -/
def jsonPublish (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  let step := postPublish cat p.1
  (step.1, jsonVerdict step.2 (rowsJson (storedTodos step.1) (readTags step.1)))

/-- `PUT /api/todos/<i>/private`. The body is ignored. The catalog write is `postConceal`. -/
def jsonConceal (p : Nat × Unit) (_req : Request) (cat : Catalog) : Catalog × Response :=
  let step := postConceal cat p.1
  (step.1, jsonVerdict step.2 (rowsJson (privateRows step.1) []))

def listResource : Resource Catalog Unit where
  path := todoListPath
  get := some listGet
  post := some listPost

def itemResource : Resource Catalog (Nat × Unit) where
  path := todoItemPath
  get := some itemGet
  put := some itemPut
  delete := some itemDelete

def tagResource : Resource Catalog (Nat × Unit) where
  path := tagPath
  get := some tagGet
  post := some tagPost
  delete := some tagDelete

def apiListResource : Resource Catalog Unit where
  path := apiListPath
  get := some jsonListGet
  post := some jsonListPost

def apiItemResource : Resource Catalog (Nat × Unit) where
  path := apiItemPath
  get := some jsonItemGet
  put := some jsonItemPut
  delete := some jsonItemDelete

def apiTagResource : Resource Catalog (Nat × Unit) where
  path := apiTagPath
  get := some jsonTagGet
  post := some jsonTagPost
  delete := some jsonTagDelete

def userResource : Resource Catalog Unit where
  path := userPath
  post := some jsonSignUp

def sessionResource : Resource Catalog Unit where
  path := sessionPath
  post := some jsonSignIn

def privateListResource : Resource Catalog Unit where
  path := privateListPath
  get := some jsonPrivateGet
  post := some jsonPrivatePost

def privateItemResource : Resource Catalog (Nat × Unit) where
  path := privateItemPath
  put := some jsonPrivatePut
  delete := some jsonPrivateDelete

def publishResource : Resource Catalog (Nat × Unit) where
  path := publishPath
  post := some jsonPublish

def concealResource : Resource Catalog (Nat × Unit) where
  path := concealPath
  put := some jsonConceal

/-- HTML resources, then `/api` todos, then sign-up, sign-in, private todos,
and the two conversions. `HEAD` uses `GET`. -/
def todoResources : Resources Catalog :=
  .cons listResource (.cons itemResource (.cons tagResource
    (.cons apiListResource (.cons apiItemResource (.cons apiTagResource
      (.cons userResource (.cons sessionResource
        (.cons privateListResource (.cons privateItemResource
          (.cons publishResource (.cons concealResource .nil)))))))))))

/-- One match. The result is the next catalog and the response. -/
def serve (req : Request) (cat : Catalog) : Catalog × Response :=
  dispatchResourcesOr todoResources missed req cat

/-- `Web.onJson`. The body is `Json.render doc` and `Content-Type` is `application/json`. -/
abbrev onJson {Params : Type} (method : Method) (path : Path Params) (params : Params)
    (doc : Json) : Request :=
  Web.onJson method path params doc

/-- The todo catalog. It starts as an empty `todos` relvar. Each step is one match. -/
def todo : App Catalog where
  init := todoInit
  step := serve

#guard (onPath .put todoItemPath (0, ()) ByteArray.empty).target.path == "/todos/0"
#guard
  (todo.step (Request.post Target.root "buy milk".toByteArray) todo.init).1.entries ==
    todo.init.entries
#guard
  let posted := (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1
  match Web.Persist.Format.readSnapshot posted.file with
  | .ok records =>
    records == [(todosName, (listCodec rowCodec).save
      [(0, { title := "buy milk", done := false })])]
  | _ => false
#guard
  let posted := (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1
  let marked := (todo.step (onPath .put todoItemPath (0, ()) ByteArray.empty) posted).1
  match Web.Persist.Format.readSnapshot marked.file with
  | .ok records =>
    records == [(todosName, (listCodec rowCodec).save
      [(0, { title := "buy milk", done := true })])]
  | _ => false
#guard
  let posted := (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1
  let deleted := (todo.step (onPath .delete todoItemPath (0, ()) ByteArray.empty) posted).1
  match Web.Persist.Format.readSnapshot deleted.file with
  | .ok records =>
    records == [(todosName, (listCodec rowCodec).save ([] : List (Nat × Task)))]
  | _ => false
#guard
  let posted := (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1
  let stepped := todo.step (onPath .get todoItemPath (0, ()) ByteArray.empty) posted
  stepped.1.entries == posted.entries &&
    stepped.2.body ==
      (render (onePage { title := "buy milk", done := false } [])).toByteArray &&
    stepped.2.body ==
      (render (todoPage [{ title := "buy milk", done := false }])).toByteArray
#guard
  let posted := (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1
  (todo.step (onPath .head todoItemPath (0, ()) ByteArray.empty) posted).2.body ==
    (todo.step (onPath .get todoItemPath (0, ()) ByteArray.empty) posted).2.body
#guard
  match readTodos (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1 with
  | some rows =>
    loadExact (listCodec rowCodec) (todoCheckpoint rows).data.toList == some rows
  | none => false
#guard
  let posted := (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1
  let tagged :=
    (todo.step (onPath .post tagPath (0, ()) "groceries".toByteArray) posted).1
  (todo.step (onPath .get todoListPath () ByteArray.empty) tagged).2.body ==
    (render (viewPage [(0, { title := "buy milk", done := false })] [(0, "groceries")])).toByteArray
#guard
  let posted := (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1
  let tagged := (todo.step (onPath .post tagPath (0, ()) "<b>".toByteArray) posted).1
  (todo.step (onPath .get todoItemPath (0, ()) ByteArray.empty) tagged).2.body ==
    (render (onePage { title := "buy milk", done := false } ["<b>"])).toByteArray &&
    String.fromUTF8? (todo.step (onPath .get todoItemPath (0, ()) ByteArray.empty) tagged).2.body ==
      some "<html><head></head><body><h1>Todos</h1><p>buy milk #&lt;b&gt;</p></body></html>"
#guard (onPath .get apiListPath () ByteArray.empty).target.path == "/api/todos"
#guard (onPath .put apiItemPath (0, ()) ByteArray.empty).target.path == "/api/todos/0"
#guard (onPath .post apiTagPath (1, ()) ByteArray.empty).target.path == "/api/todos/1/tags"
#guard
  let body := (Json.render (titleJson "buy milk")).toByteArray
  readTodos (todo.step (onPath .post todoListPath () body) todo.init).1 ==
    some [(0, { title := Json.render (titleJson "buy milk"), done := false })]
#guard
  let req := onJson .post apiListPath () (titleJson "buy milk")
  readTodos (todo.step req todo.init).1 ==
    some [(0, { title := "buy milk", done := false })]
#guard
  let body := (Json.render (titleJson "buy milk")).toByteArray
  (todo.step (onPath .post apiListPath () body) todo.init).1.entries == todo.init.entries
#guard
  let bad := onJson .post apiListPath () (.obj [("done", .bool false)])
  (todo.step bad todo.init).1.entries == todo.init.entries &&
    (todo.step bad todo.init).2.status == Status.badRequest
#guard
  let req := onJson .post apiListPath () (titleJson "buy milk")
  let posted := (todo.step req todo.init).1
  (todo.step (onPath .get apiListPath () ByteArray.empty) posted).2.body ==
    (Json.render (rowsJson [(0, { title := "buy milk", done := false })] [])).toByteArray &&
    (todo.step (onPath .head apiListPath () ByteArray.empty) posted).2.body ==
      (todo.step (onPath .get apiListPath () ByteArray.empty) posted).2.body
#guard
  (todo.step (onJson .post apiTagPath (3, ()) (nameJson "x")) todo.init).2.status ==
    Status.notFound
#guard
  let req := onJson .post apiListPath () (titleJson "buy milk")
  let posted := (todo.step req todo.init).1
  (todo.step (onPath .get apiItemPath (0, ()) ByteArray.empty) posted).2.body ==
    (Json.render (rowJson (0, { title := "buy milk", done := false }) [])).toByteArray
#guard (onPath .post userPath () ByteArray.empty).target.path == "/api/users"
#guard (onPath .post sessionPath () ByteArray.empty).target.path == "/api/session"
#guard
  let req := onJson .post userPath () (credJson "ada" "s")
  let stepped := todo.step req todo.init
  readUsers stepped.1 == [{ name := "ada", secret := "s" }] &&
    stepped.2.status == Status.ok &&
    stepped.2.body == (Json.render (userJson "ada")).toByteArray &&
    readTodos stepped.1 == readTodos todo.init
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let again := todo.step (onJson .post userPath () (credJson "ada" "other")) opened
  again.2.status == Status.conflict && readUsers again.1 == readUsers opened
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signed := todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened
  signed.2.status == Status.ok &&
    readSession signed.1 == ["ada"] &&
    readTodos signed.1 == readTodos opened &&
    signed.2.body == (Json.render (userJson "ada")).toByteArray
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let missed := todo.step (onJson .post sessionPath () (credJson "ada" "no")) opened
  missed.2.status == Status.notFound &&
    readSession missed.1 == [] &&
    missed.1.entries == opened.entries
#guard
  let bad := onJson .post userPath () (.obj [("name", .str "ada")])
  (todo.step bad todo.init).1.entries == todo.init.entries &&
    (todo.step bad todo.init).2.status == Status.badRequest
#guard (onPath .get privateListPath () ByteArray.empty).target.path == "/api/private"
#guard (onPath .put privateItemPath (0, ()) ByteArray.empty).target.path == "/api/private/0"
#guard
  let req := onJson .post privateListPath () (titleJson "buy milk")
  let stepped := todo.step req todo.init
  stepped.1.entries == todo.init.entries && stepped.2.status == Status.unauthorized
#guard
  let bad := onJson .post privateListPath () (.obj [("done", .bool false)])
  (todo.step bad todo.init).1.entries == todo.init.entries &&
    (todo.step bad todo.init).2.status == Status.badRequest
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signedIn := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened).1
  let req := onJson .post privateListPath () (titleJson "buy milk")
  let stepped := todo.step req signedIn
  readPrivate stepped.1 == [(0, ("ada", { title := "buy milk", done := false }))] &&
    stepped.2.status == Status.ok &&
    stepped.2.body ==
      (Json.render (rowsJson [(0, { title := "buy milk", done := false })] [])).toByteArray &&
    readTodos stepped.1 == readTodos signedIn &&
    (todo.step (onPath .get todoListPath () ByteArray.empty) stepped.1).2.body ==
      (todo.step (onPath .get todoListPath () ByteArray.empty) signedIn).2.body
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signedIn := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened).1
  let posted := (todo.step (onJson .post privateListPath () (titleJson "buy milk")) signedIn).1
  (todo.step (onPath .get privateListPath () ByteArray.empty) posted).1.entries ==
      posted.entries &&
    (todo.step (onPath .get privateListPath () ByteArray.empty) posted).2.body ==
      (Json.render (rowsJson [(0, { title := "buy milk", done := false })] [])).toByteArray &&
    (todo.step (onPath .head privateListPath () ByteArray.empty) posted).2.body ==
      (todo.step (onPath .get privateListPath () ByteArray.empty) posted).2.body
#guard
  (todo.step (onPath .get privateListPath () ByteArray.empty) todo.init).2.status ==
    Status.unauthorized &&
    (todo.step (onPath .get privateListPath () ByteArray.empty) todo.init).1.entries ==
      todo.init.entries
#guard
  let ada := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let both := (todo.step (onJson .post userPath () (credJson "bob" "t")) ada).1
  let asAda := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) both).1
  let adaMilk := (todo.step (onJson .post privateListPath () (titleJson "milk")) asAda).1
  let asBob := (todo.step (onJson .post sessionPath () (credJson "bob" "t")) adaMilk).1
  let bobEggs := (todo.step (onJson .post privateListPath () (titleJson "eggs")) asBob).1
  let back := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) bobEggs).1
  let seen := todo.step (onPath .get privateListPath () ByteArray.empty) back
  seen.1.entries == back.entries &&
    seen.2.body ==
      (Json.render (rowsJson [(0, { title := "milk", done := false })] [])).toByteArray &&
    mine "bob" (readPrivate back) == [(0, { title := "eggs", done := false })]
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signedIn := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened).1
  let missed := todo.step (onPath .put privateItemPath (0, ()) ByteArray.empty) signedIn
  missed.2.status == Status.notFound && missed.1.entries == signedIn.entries
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signedIn := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened).1
  let posted := (todo.step (onJson .post privateListPath () (titleJson "buy milk")) signedIn).1
  let once := todo.step (onPath .put privateItemPath (0, ()) ByteArray.empty) posted
  let twice := todo.step (onPath .put privateItemPath (0, ()) ByteArray.empty) once.1
  once.2.status == Status.ok && twice.2.status == Status.ok &&
    twice.1.entries == once.1.entries &&
    readPrivate twice.1 == [(0, ("ada", { title := "buy milk", done := true }))]
#guard (onPath .post publishPath (0, ()) ByteArray.empty).target.path ==
  "/api/private/0/public"
#guard (onPath .put concealPath (0, ()) ByteArray.empty).target.path ==
  "/api/todos/0/private"
#guard
  let req := onPath .post publishPath (0, ()) ByteArray.empty
  let stepped := todo.step req todo.init
  stepped.1.entries == todo.init.entries && stepped.2.status == Status.unauthorized
#guard
  let req := onPath .put concealPath (0, ()) ByteArray.empty
  let stepped := todo.step req todo.init
  stepped.1.entries == todo.init.entries && stepped.2.status == Status.unauthorized
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signedIn := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened).1
  let posted :=
    (todo.step (onJson .post privateListPath () (titleJson "buy milk")) signedIn).1
  let moved := todo.step (onPath .post publishPath (0, ()) ByteArray.empty) posted
  readPrivate moved.1 == [] &&
    readTodos moved.1 == some [(0, { title := "buy milk", done := false })] &&
    moved.2.status == Status.ok &&
    moved.2.body ==
      (Json.render (rowsJson [(0, { title := "buy milk", done := false })] [])).toByteArray &&
    (todo.step (onPath .get todoListPath () ByteArray.empty) moved.1).2.body ==
      (render (todoPage [{ title := "buy milk", done := false }])).toByteArray
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signedIn := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened).1
  let missed := todo.step (onPath .post publishPath (3, ()) ByteArray.empty) signedIn
  missed.2.status == Status.notFound && missed.1.entries == signedIn.entries
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signedIn := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened).1
  let posted := (todo.step (onPath .post todoListPath () "buy milk".toByteArray) signedIn).1
  let moved := todo.step (onPath .put concealPath (0, ()) ByteArray.empty) posted
  readTodos moved.1 == some [] &&
    readPrivate moved.1 == [(0, ("ada", { title := "buy milk", done := false }))] &&
    moved.2.status == Status.ok &&
    moved.2.body ==
      (Json.render (rowsJson [(0, { title := "buy milk", done := false })] [])).toByteArray
#guard
  let opened := (todo.step (onJson .post userPath () (credJson "ada" "s")) todo.init).1
  let signedIn := (todo.step (onJson .post sessionPath () (credJson "ada" "s")) opened).1
  let missed := todo.step (onPath .put concealPath (3, ()) ByteArray.empty) signedIn
  missed.2.status == Status.notFound && missed.1.entries == signedIn.entries

end Todo
