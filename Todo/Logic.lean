/-
Commands for the todo catalog.

A storage command assigns one relational expression. The catalog evaluates it.
`postTitle`, `putTodo`, `dropTodo`, `postName`, and `dropName` choose which
storage command a decoded title, tag name, or index runs. `openAccount` and
`openSession` do the same for a decoded name and check string. `postPrivate`,
`putPrivate`, and `dropPrivate` do the same for the signed-in user's private
items. `postPublish` and `postConceal` move one item between that user's
private list and the public list. They return the next catalog and a `Verdict`.

A command takes the decoded title or tag name, not the request body. It does
not see a request, a response, a path, a status, or a page.
-/

import Todo.Db

namespace Todo

open Web
open Web.Rel

/-- Store `todos UNION` one open row at a fresh id. -/
def postTodos (cat : Catalog) (title : String) : Catalog :=
  storeTodos cat (addQuery todosRel title)

/-- Store the `UPDATE` that marks id `i` done. -/
def markTodo (cat : Catalog) (i : Nat) : Catalog :=
  storeTodos cat (markQuery todosRel i)

/-- Store the delete of id `i` on `todos`, then on `tags`.
The tag expression is read from the catalog before the todo write.
Other ids stay. -/
def deleteTodo (cat : Catalog) (i : Nat) : Catalog :=
  storeTagsFrom cat (storeTodos cat (dropQuery todosRel i))
    (dropTagsOf todosRel tagsRel i)

/-- Store `INSERT (i, name)` into `tags` when item `i` is one row. -/
def addTag (cat : Catalog) (i : Nat) (name : String) : Catalog :=
  storeTags cat (addTagQuery todosRel tagsRel i name)

/-- Store `DELETE` of `(i, name)` from `tags` when item `i` is one row. -/
def removeTag (cat : Catalog) (i : Nat) (name : String) : Catalog :=
  storeTags cat
    (removeTagQuery todosRel tagsRel i name)

/-- What a decoded command did. `accept` stored it, `invalid` was not a value,
`absent` named something that is not stored, `taken` is a name already stored,
and `unsigned` has no single signed-in name. -/
inductive Verdict where
  | accept
  | invalid
  | absent
  | taken
  | unsigned
  deriving BEq

/-- Store a decoded title. `none` is not a title, so the catalog stays. -/
def postTitle (cat : Catalog) (title : Option String) : Catalog × Verdict :=
  match title with
  | none => (cat, .invalid)
  | some title => (postTodos cat title, .accept)

/-- Mark id `i`. The write is `markTodo`. The verdict is `absent` when `i` is not one row. -/
def putTodo (cat : Catalog) (i : Nat) : Catalog × Verdict :=
  (markTodo cat i,
    match foundItem i (storedTodos cat) with
    | none => .absent
    | some _ => .accept)

/-- Delete id `i`. The write is `deleteTodo`. The verdict is `absent` when `i` is not one row. -/
def dropTodo (cat : Catalog) (i : Nat) : Catalog × Verdict :=
  (deleteTodo cat i,
    match foundItem i (storedTodos cat) with
    | none => .absent
    | some _ => .accept)

/-- Add a tag name. A missing item is `absent` and does not read the name.
A missing name is `invalid`. A present item stores `addTag`. -/
def postName (cat : Catalog) (i : Nat) (name : Option String) : Catalog × Verdict :=
  match foundItem i (storedTodos cat) with
  | none => (cat, .absent)
  | some _ =>
    match name with
    | none => (cat, .invalid)
    | some name => (addTag cat i name, .accept)

/-- Remove a tag name. A missing item is `absent` and does not read the name.
A missing name is `invalid`. A name that is not stored is `absent`. -/
def dropName (cat : Catalog) (i : Nat) (name : Option String) : Catalog × Verdict :=
  match foundItem i (storedTodos cat) with
  | none => (cat, .absent)
  | some _ =>
    match name with
    | none => (cat, .invalid)
    | some name =>
      let cat' := removeTag cat i name
      let tags' := readTags cat'
      if tags' == readTags cat then (cat', .absent) else (cat', .accept)

/-- Store a new account. `none` is not a name and a check string.
A name that is already stored is `taken` and the accounts stay. -/
def openAccount (cat : Catalog) (cred : Option (String × String)) : Catalog × Verdict :=
  match cred with
  | none => (cat, .invalid)
  | some (name, secret) =>
    let cat' := signUp cat name secret
    if readUsers cat' == readUsers cat then (cat', .taken) else (cat', .accept)

/-- Open a session for an account. `none` is not a name and a check string.
A name that does not match is `absent`. Signing in again is still `accept`. -/
def openSession (cat : Catalog) (cred : Option (String × String)) : Catalog × Verdict :=
  branchPair cred cat (fun name secret => signIn cat name secret) .invalid
    (fun name secret =>
      match foundUser name secret (readUsers cat) with
      | none => .absent
      | some _ => .accept)

/-- The signed-in name, when `session` is exactly one row. -/
def signed (cat : Catalog) : Option String :=
  match readSession cat with
  | [name] => some name
  | _ => none

/-- Store a private title for the signed-in user. `none` is not a title.
No signed-in name is `unsigned` and writes nothing. -/
def postPrivate (cat : Catalog) (title : Option String) : Catalog × Verdict :=
  match title with
  | none => (cat, .invalid)
  | some title =>
    branch (signed cat) cat (fun name => addPrivate cat name title) .unsigned
      (fun _ => .accept)

/-- Mark the signed-in user's item `i`. No signed-in name is `unsigned`.
A missing item is `absent` and writes nothing. -/
def putPrivate (cat : Catalog) (i : Nat) : Catalog × Verdict :=
  branch (signed cat) cat (fun name => markPrivate cat name i) .unsigned
    (fun name =>
      match foundPrivate name i (readPrivate cat) with
      | none => .absent
      | some _ => .accept)

/-- Delete the signed-in user's item `i`. No signed-in name is `unsigned`.
A missing item is `absent` and writes nothing. -/
def dropPrivate (cat : Catalog) (i : Nat) : Catalog × Verdict :=
  branch (signed cat) cat (fun name => deletePrivate cat name i) .unsigned
    (fun name =>
      match foundPrivate name i (readPrivate cat) with
      | none => .absent
      | some _ => .accept)

/-- Publish the signed-in user's private item `i`. No signed-in name is `unsigned`.
A missing item is `absent`. The task keeps its done flag and joins the public list. -/
def postPublish (cat : Catalog) (i : Nat) : Catalog × Verdict :=
  match signed cat with
  | none => (cat, .unsigned)
  | some name =>
    (publishPrivate cat name i,
      match foundPrivate name i (readPrivate cat) with
      | none => .absent
      | some _ => .accept)

/-- Conceal public item `i` into the signed-in user's private list.
No signed-in name is `unsigned`. A missing item is `absent`.
The task keeps its done flag. Its public tags are dropped. -/
def postConceal (cat : Catalog) (i : Nat) : Catalog × Verdict :=
  match signed cat with
  | none => (cat, .unsigned)
  | some name =>
    (concealPublic cat name i,
      match foundItem i (storedTodos cat) with
      | none => .absent
      | some _ => .accept)

/-- A correct app starts from one empty `todos` relvar. -/
abbrev todoInit : Catalog :=
  Catalog.write Catalog.empty rowCodec todosName (ofList [])

/- Catalog checks. Each one runs a command and does not mention a request. -/

#guard readTodos todoInit == some []

#guard
  match postTitle todoInit (some "buy milk") with
  | (cat, .accept) =>
    readTodos cat == some [(0, { title := "buy milk", done := false })]
  | _ => false

#guard
  let posted := (postTitle todoInit (some "buy milk")).1
  match putTodo posted 0 with
  | (cat, .accept) =>
    readTodos cat == some [(0, { title := "buy milk", done := true })]
  | _ => false

#guard
  let posted := (postTitle todoInit (some "buy milk")).1
  let once := putTodo posted 0
  let twice := putTodo once.1 0
  once.2 == .accept && twice.2 == .accept &&
    !(once.1.entries == posted.entries) &&
    twice.1.entries == once.1.entries &&
    readTodos twice.1 == some [(0, { title := "buy milk", done := true })]

#guard
  let milk := (postTitle todoInit (some "buy milk")).1
  let eggs := (postTitle milk (some "eggs")).1
  match dropTodo eggs 0 with
  | (cat, .accept) =>
    readTodos cat == some [(1, { title := "eggs", done := false })]
  | _ => false

#guard
  let milk := (postTitle todoInit (some "buy milk")).1
  let eggs := (postTitle milk (some "eggs")).1
  let dropped := (dropTodo eggs 0).1
  match postTitle dropped (some "bread") with
  | (cat, .accept) =>
    readTodos cat == some
      [(1, { title := "eggs", done := false }),
       (2, { title := "bread", done := false })]
  | _ => false

#guard
  let posted := (postTitle todoInit (some "buy milk")).1
  match dropTodo posted 3 with
  | (cat, .absent) =>
    readTodos cat == some [(0, { title := "buy milk", done := false })]
  | _ => false

#guard
  let posted := (postTitle todoInit (some "buy milk")).1
  match dropTodo posted 0 with
  | (cat, .accept) => readTodos cat == some ([] : List (Nat × Task))
  | _ => false

#guard
  let posted := (postTitle todoInit (some "buy milk")).1
  match postName posted 0 (some "groceries") with
  | (cat, .accept) =>
    readTodos cat == readTodos posted && readTags cat == [(0, "groceries")]
  | _ => false

#guard
  let posted := (postTitle todoInit (some "buy milk")).1
  let tagged := (postName posted 0 (some "groceries")).1
  (postName tagged 0 (some "groceries")).1.entries == tagged.entries

#guard
  let posted := (postTitle todoInit (some "buy milk")).1
  match postName posted 3 (some "groceries") with
  | (cat, .absent) => cat.entries == posted.entries
  | _ => false

#guard
  let milk := (postTitle todoInit (some "buy milk")).1
  let eggs := (postTitle milk (some "eggs")).1
  let tagged := (postName eggs 1 (some "dairy")).1
  readTags (dropTodo tagged 0).1 == [(1, "dairy")]

#guard
  let posted := (postTitle todoInit (some "buy milk")).1
  let tagged := (postName posted 0 (some "groceries")).1
  match dropName tagged 0 (some "groceries") with
  | (cat, .accept) => readTags cat == []
  | _ => false

#guard
  match openAccount todoInit (some ("ada", "s")) with
  | (cat, .accept) =>
    readUsers cat == [{ name := "ada", secret := "s" }] &&
      readTodos cat == readTodos todoInit
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  match openAccount opened (some ("ada", "other")) with
  | (cat, .taken) => readUsers cat == readUsers opened && cat.entries == opened.entries
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  match openSession opened (some ("ada", "s")) with
  | (cat, .accept) =>
    readSession cat == ["ada"] && readUsers cat == readUsers opened
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signed := openSession opened (some ("ada", "s"))
  signed.2 == .accept &&
    (openSession signed.1 (some ("ada", "s"))).2 == .accept &&
    (openSession signed.1 (some ("ada", "s"))).1.entries == signed.1.entries

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  match openSession opened (some ("ada", "no")) with
  | (cat, .absent) => readSession cat == [] && cat.entries == opened.entries
  | _ => false

#guard
  match openSession todoInit (some ("ada", "s")) with
  | (cat, .absent) => cat.entries == todoInit.entries && readSession cat == []
  | _ => false

#guard
  let ada := (openAccount todoInit (some ("ada", "s"))).1
  let both := (openAccount ada (some ("bob", "t"))).1
  readSession (openSession both (some ("bob", "t"))).1 == ["bob"] &&
    readUsers both ==
      [{ name := "bob", secret := "t" }, { name := "ada", secret := "s" }]

#guard
  match openAccount todoInit (some ("", "")) with
  | (_, .accept) => true
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  match postPrivate signedIn (some "buy milk") with
  | (cat, .accept) =>
    readPrivate cat == [(0, ("ada", { title := "buy milk", done := false }))] &&
      readTodos cat == readTodos signedIn && readSession cat == ["ada"]
  | _ => false

#guard
  match postPrivate todoInit (some "buy milk") with
  | (cat, .unsigned) => cat.entries == todoInit.entries
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  (postPrivate signedIn none).2 == .invalid &&
    (postPrivate signedIn none).1.entries == signedIn.entries

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let posted := (postPrivate signedIn (some "buy milk")).1
  let once := putPrivate posted 0
  let twice := putPrivate once.1 0
  once.2 == .accept && twice.2 == .accept &&
    !(once.1.entries == posted.entries) &&
    twice.1.entries == once.1.entries &&
    readPrivate twice.1 == [(0, ("ada", { title := "buy milk", done := true }))]

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  match putPrivate signedIn 3 with
  | (cat, .absent) => cat.entries == signedIn.entries
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let posted := (postPrivate signedIn (some "buy milk")).1
  match dropPrivate posted 0 with
  | (cat, .accept) => readPrivate cat == [] && readTodos cat == readTodos posted
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  match dropPrivate signedIn 3 with
  | (cat, .absent) => cat.entries == signedIn.entries
  | _ => false

#guard
  let ada := (openAccount todoInit (some ("ada", "s"))).1
  let both := (openAccount ada (some ("bob", "t"))).1
  let asAda := (openSession both (some ("ada", "s"))).1
  let adaMilk := (postPrivate asAda (some "milk")).1
  let asBob := (openSession adaMilk (some ("bob", "t"))).1
  let bobEggs := (postPrivate asBob (some "eggs")).1
  let back := (openSession bobEggs (some ("ada", "s"))).1
  let adaBread := postPrivate back (some "bread")
  adaBread.2 == .accept &&
    mine "ada" (readPrivate adaBread.1) ==
      [(0, { title := "milk", done := false }), (1, { title := "bread", done := false })] &&
    mine "bob" (readPrivate adaBread.1) == mine "bob" (readPrivate back) &&
    mine "bob" (readPrivate back) == [(0, { title := "eggs", done := false })] &&
    readTodos adaBread.1 == readTodos todoInit

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let milk := (postPrivate signedIn (some "milk")).1
  let eggs := (postPrivate milk (some "eggs")).1
  match dropPrivate eggs 0 with
  | (cat, .accept) =>
    readPrivate cat == [(0, ("ada", { title := "eggs", done := false }))]
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let posted := (postPrivate signedIn (some "buy milk")).1
  match postPublish posted 0 with
  | (cat, .accept) =>
    readTodos cat == some [(0, { title := "buy milk", done := false })] &&
      readPrivate cat == [] && readSession cat == ["ada"] && readTags cat == []
  | _ => false

#guard
  match postPublish todoInit 0 with
  | (cat, .unsigned) => cat.entries == todoInit.entries
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  match postPublish signedIn 3 with
  | (cat, .absent) => cat.entries == signedIn.entries
  | _ => false

#guard
  let ada := (openAccount todoInit (some ("ada", "s"))).1
  let both := (openAccount ada (some ("bob", "t"))).1
  let asAda := (openSession both (some ("ada", "s"))).1
  let adaMilk := (postPrivate asAda (some "milk")).1
  let asBob := (openSession adaMilk (some ("bob", "t"))).1
  match postPublish asBob 0 with
  | (cat, .absent) =>
    cat.entries == asBob.entries &&
      readPrivate cat == [(0, ("ada", { title := "milk", done := false }))]
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let milk := (postPrivate signedIn (some "milk")).1
  let marked := (putPrivate milk 0).1
  match postPublish marked 0 with
  | (cat, .accept) =>
    readTodos cat == some [(0, { title := "milk", done := true })] &&
      readPrivate cat == []
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let milk := (postPrivate signedIn (some "milk")).1
  let eggs := (postPrivate milk (some "eggs")).1
  match postPublish eggs 0 with
  | (cat, .accept) =>
    readTodos cat == some [(0, { title := "milk", done := false })] &&
      readPrivate cat == [(0, ("ada", { title := "eggs", done := false }))]
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let posted := (postTitle signedIn (some "buy milk")).1
  match postConceal posted 0 with
  | (cat, .accept) =>
    readTodos cat == some [] &&
      readPrivate cat == [(0, ("ada", { title := "buy milk", done := false }))] &&
      readTags cat == [] && readSession cat == ["ada"]
  | _ => false

#guard
  match postConceal todoInit 0 with
  | (cat, .unsigned) => cat.entries == todoInit.entries
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  match postConceal signedIn 3 with
  | (cat, .absent) => cat.entries == signedIn.entries
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let posted := (postTitle signedIn (some "buy milk")).1
  let marked := (putTodo posted 0).1
  match postConceal marked 0 with
  | (cat, .accept) =>
    readPrivate cat == [(0, ("ada", { title := "buy milk", done := true }))] &&
      readTodos cat == some []
  | _ => false

#guard
  let opened := (openAccount todoInit (some ("ada", "s"))).1
  let signedIn := (openSession opened (some ("ada", "s"))).1
  let milk := (postTitle signedIn (some "milk")).1
  let eggs := (postTitle milk (some "eggs")).1
  let tagged := (postName eggs 1 (some "later")).1
  match postConceal tagged 0 with
  | (cat, .accept) =>
    readTodos cat == some [(1, { title := "eggs", done := false })] &&
      readPrivate cat == [(0, ("ada", { title := "milk", done := false }))] &&
      readTags cat == [(1, "later")]
  | _ => false

end Todo
