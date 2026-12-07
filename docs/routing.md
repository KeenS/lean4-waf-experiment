# Routing

A path is an indexed inductive value. The index is the product of the captures, ending in `Unit`. A literal segment adds no parameter. A handler is a function of that product, so the wrong arity or the wrong capture type does not compile.

Modules: `Web/Router.lean`, `Web/Form.lean`, `Web/Query.lean`, `Web/Json.lean`.

## Paths

```lean
structure Seg where
  value : String
  ok : segOk value = true

inductive Path : Type → Type 1 where
  | root : Path Unit
  | lit : (seg : String) → segOk seg = true → Path ρ → Path ρ
  | str : (name : String) → Path ρ → Path (Seg × ρ)
  | nat : (name : String) → Path ρ → Path (Nat × ρ)
```

A literal is one non-empty segment of unreserved characters (RFC 3986): letters, digits, `-`, `.`, `_`, `~`. A `Seg` capture is the same class, so it stays one segment. A `nat` capture is a decimal segment. `Nat.repr` is the spelling the matcher accepts, so `05` is not the capture `5` when the pattern is a literal, and a literal `05` is not the `nat` capture of `5`.

```lean
def renderPath {ρ} (p : Path ρ) (params : ρ) : String
def matchSegs {ρ} : Path ρ → List String → Option ρ

theorem match_render (p) (params) :
    matchSegs p (pathSegs p params) = some params

theorem renderPath_ok (p) (params) :
    pathOk (renderPath p params) = true
```

`splitAbs` splits an absolute path into segments. `split_renderPath` says rendering and splitting are inverses on the segments a path produces. `pathMiss p q = true` means every filling of `q` fails `matchSegs` against `p`. `matchSegs_pathMiss` is that fact.

## Links and HTML routes

```lean
structure Link {Params} (path : Path Params) where
  params : Params

structure Route (Params : Type) where
  path : Path Params
  handler : Params → Html
```

`Link.href` is `renderPath` of the path at `params`. `Link.anchor` is an `<a>` whose `href` is that string, so the URL is a path value. `Route.handle` matches a target and runs the handler. `Route.link` builds a `Link` of this route's path, so the parameter type has to be this path's index.

```lean
theorem handle_target (r) (params) :
    r.handle (r.target params) = some (r.handler params)

theorem handle_link (r) (l : Link r.path) :
    r.handle l.target = some (r.handler l.params)
```

A link of a path that was not declared has a different type. A handler `Seg → Html` does not inhabit `Route (Nat × Unit)`.

## Resources

An application that changes state uses `Resource`, not `Route`. One resource is one path. `HEAD` uses the `GET` handler. A missing verb does not match, and dispatch tries the next resource.

```lean
abbrev Act (S) (Params) := Params → Request → S → S × Response

structure Resource (S) (Params) where
  path : Path Params
  get : Option (Act S Params) := none
  post : Option (Act S Params) := none
  put : Option (Act S Params) := none
  delete : Option (Act S Params) := none

inductive Resources (S) where
  | nil
  | cons {Params} : Resource S Params → Resources S → Resources S
```

`dispatchResources` returns the first resource whose verb is present and whose path matches. The handler receives the parsed parameters, the request, and the state. It does not read the path string. `dispatchResourcesOr` runs `fallback` when nothing matches.

```lean
def onPath (method) (path) (params) (body) : Request

theorem dispatch_at (ep) (rest) (params) (body) (s) :
    dispatch (.cons ep rest) (onPath ep.method ep.path params body) s =
      some (ep.handle params (onPath …) s)
```

`FirstMatch` names the resource a table runs for a method and a segment list. The todo proofs use it so a later file can say which handler ran without unfolding the table.

`Endpoint` and `dispatch` are the single-method form: one method, one path, one handler. A resource table is the form the todo application uses.

## Forms

A form and its `POST` handler share one `Schema`. The index is the product of the fields, ending in `Unit`.

```lean
inductive Schema : Type → Type 1 where
  | nil : Schema Unit
  | text : FieldName → Schema ρ → Schema (FormText × ρ)
  | nat : FieldName → Schema ρ → Schema (Nat × ρ)

structure Form (Values : Type) where
  schema : Schema Values
  handler : Values → Html
  forgery : Bool
```

`FormText` is unreserved characters, so the body needs no further escaping. `FieldName` is a name `render` keeps.

`Form.page` emits `<form method="post">` whose inputs are the schema fields, in order. The hidden input named `csrf` is included exactly when the caller passes a token, and the type of `page` requires `token.isSome = f.forgery`.

```lean
theorem fields (f) (action) (token) … :
    readInputs (the form's children) = schemaFields f.schema

theorem emits_exactly (f) (action) (token) … :
    -- forgeryValue of the page is the token when forgery is true, and none otherwise

theorem run_encode (f) (v) (token) … :
    -- Form.run accepts bodyOf, including the token exactly when required

theorem run_omitted (f) (v) (t) (hf : f.forgery = true) :
    -- the schema body with the token field left out is rejected
```

`encode` writes `application/x-www-form-urlencoded` pairs in schema order, with no extra fields. `decodePairs` accepts those names in that order and returns `Values`.

## Query strings

The target already stores the raw query. A handler reads it with a schema and does not scan the string.

```lean
inductive QSchema : Type → Type 1 where
  | nil : QSchema Unit
  | str : QName → QSchema ρ → QSchema (String × ρ)
  | nat : QName → QSchema ρ → QSchema (Nat × ρ)

def queryOf {ρ} (t : Target) (s : QSchema ρ) : Option ρ
def readQuery {ρ} (req : Request) (s : QSchema ρ) : Option ρ
```

Unreserved characters stay as themselves. Other ASCII bytes use `%HH`. `+` decodes as a space. A dangling `%` fails. An absent query and `?` with an empty query are both no pairs. Names are non-empty and unreserved, so they are not percent-encoded.

```lean
theorem query_round (s) (v) (h : qAscii s v) :
    -- parse (render s v) = some v
```

`qAscii` asks every string slot to be ASCII, which is the condition the percent-encoding round trip uses.

## JSON

```lean
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (fs : List (String × Json))
```

Numbers are integers. Objects keep key order. `Json.get` returns the first matching key. `Json.render` and `Json.parse` round-trip:

```lean
theorem parse_render (j : Json) : parse (render j) = some j
```

`Request.readJson` succeeds when `Content-Type` is `application/json` and the body is one JSON value. `jsonResponse` sends `Json.render` with that content type and a `Content-Length` of the UTF-8 size. `jsonResponse_wraps` is the same shape of fact as `htmlResponse_wraps`.

`onJson method path params doc` builds a request whose target is `path` rendered at `params`, whose body is `Json.render doc`, and whose `Content-Type` is `application/json`.

```lean
theorem onJson_match (path) (params) (method) (doc) :
    matchSegs path (splitAbs (onJson method path params doc).target.path) = some params

theorem onJson_read (method) (path) (params) (doc) :
    (onJson method path params doc).readJson = some doc
```

`onJson_miss` carries a path miss through that request, the same way `onPath_miss` does for a raw body.
