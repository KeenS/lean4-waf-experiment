/-
The todo catalog.

`todos` stores `(id, task)`. `tags` stores `(id, name)`.
A public id stays put when another id is deleted.
`users` stores an account. `session` stores the signed-in name.
`private` stores `(index, owner, task)`. That index belongs to the owner
and stays dense.
Queries are expressions. A list below is one `Catalog.eval` of a whole
expression, not a list returned by a combinator. Keyed create, read, update,
and delete are `Web.Crud`. This file does not issue a command, and it does
not see a request, a path, or a response.
-/

import Web.Persist

namespace Todo

open Web
open Web.Rel

/-- One item. `done` starts false and is only ever set true. -/
structure Task where
  title : String
  done : Bool
  deriving DecidableEq, Repr

/-- The relvar that stores the items. -/
def todosName : String := "todos"

/-- The relvar that stores tags. A row is an item id and a tag name. -/
def tagsName : String := "tags"

/-- One task is a title string and a done flag. -/
def taskCodec : Codec Task :=
  (pairCodec stringCodec boolCodec).map
    (fun p => { title := p.1, done := p.2 })
    (fun t => (t.title, t.done))
    (fun _ => rfl)

/-- A row is an id and a task. -/
def rowCodec : Codec (Nat × Task) :=
  pairCodec natCodec taskCodec

/-- A tag row is an id and a name. -/
def tagCodec : Codec (Nat × String) :=
  pairCodec natCodec stringCodec

/-- The public item collection. -/
def todosVar : Crud.Relvar (Nat × Task) :=
  { name := todosName, codec := rowCodec }

/-- The tag collection. A row is an item id and a tag name. -/
def tagsVar : Crud.Relvar (Nat × String) :=
  { name := tagsName, codec := tagCodec }

/-- The live `todos` relvar. This is `todosVar.query`. -/
def todosRel : Query (Nat × Task) :=
  relvar todosName rowCodec

/-- The live `tags` relvar. This is `tagsVar.query`. -/
def tagsRel : Query (Nat × String) :=
  relvar tagsName tagCodec

/-- The tasks in relvar order. -/
def tasksOf (rows : List (Nat × Task)) : List Task :=
  rows.map Prod.snd

/-- The row at `i`, when the restricted relation is one row. -/
def foundTask : List (Nat × Task) → Option Task
  | [(_, t)] => some t
  | _ => none

/-- Replace a not-yet-done row at `i` with the same row marked done. -/
def markAt (i : Nat) (p : Nat × Task) : Nat × Task :=
  if p.1 == i && !p.2.done then (p.1, { p.2 with done := true }) else p

/-- Read the row at `i`. An abbreviation, so a proof of `Crud.whenOne` matches it. -/
abbrev oneQuery (q : Query (Nat × Task)) (i : Nat) : Query (Nat × Task) :=
  Crud.read q i

/-- Create one open row. The id is one past every id `q` still denotes. -/
def addQuery (q : Query (Nat × Task)) (title : String) : Query (Nat × Task) :=
  Crud.create q { title := title, done := false }

/-- Update id `i` to done when it is still open.
A missing id matches nothing, so the relation stays. -/
def markQuery (q : Query (Nat × Task)) (i : Nat) : Query (Nat × Task) :=
  Crud.update q (fun p => p.1 == i && !p.2.done) (markAt i)

/-- Delete id `i`. Every other id stays. -/
def dropQuery (q : Query (Nat × Task)) (i : Nat) : Query (Nat × Task) :=
  Crud.delete q i

/-- Drop the tags of id `i`. Tags of every other id stay. -/
def dropTags (q : Query (Nat × String)) (i : Nat) : Query (Nat × String) :=
  Crud.delete q i

/-- `dropTags` when `items` has exactly one row at `i`. Otherwise the tags stay. -/
def dropTagsOf (items : Query (Nat × Task)) (tags : Query (Nat × String)) (i : Nat) :
    Query (Nat × String) :=
  Crud.whenOne items i (Crud.delete tags i) tags

/-- `INSERT (i, name)` when `items` has exactly one row at `i`. -/
def addTagQuery (items : Query (Nat × Task)) (tags : Query (Nat × String)) (i : Nat)
    (name : String) : Query (Nat × String) :=
  Crud.whenOne items i (insert tags (i, name)) tags

/-- `DELETE` of `(i, name)` when `items` has exactly one row at `i`. -/
def removeTagQuery (items : Query (Nat × Task)) (tags : Query (Nat × String)) (i : Nat)
    (name : String) : Query (Nat × String) :=
  Crud.whenOne items i (delete tags (fun p => p.1 == i && p.2 == name)) tags

/-- Write `new` over the relvar. Equal rows stay as they are. -/
def saved (cat : Catalog) (old new : List (Nat × Task)) : Catalog :=
  Catalog.writeIf cat rowCodec todosName old new

/-- Write tag rows. Equal rows stay as they are. -/
def savedTags (cat : Catalog) (old new : List (Nat × String)) : Catalog :=
  Catalog.writeIf cat tagCodec tagsName old new

/-- Tags stored under `tags`. A missing or unreadable relvar is an empty list. -/
def readTags (cat : Catalog) : List (Nat × String) :=
  Catalog.readList cat tagCodec tagsName

/-- The rows stored under `todos`, when the bytes decode. -/
def readTodos (cat : Catalog) : Option (List (Nat × Task)) :=
  (Catalog.read cat rowCodec todosName).map (·.rows)

/-- The stored todo rows. An unreadable relvar is empty. -/
def storedTodos (cat : Catalog) : List (Nat × Task) :=
  (readTodos cat).getD []

/-- Write `q` over `todos`. The expression is read from this catalog. -/
def storeTodos (cat : Catalog) (q : Query (Nat × Task)) : Catalog :=
  Catalog.assign cat rowCodec todosName q

/-- Write `q` over `tags`. The expression is read from this catalog. -/
def storeTags (cat : Catalog) (q : Query (Nat × String)) : Catalog :=
  Catalog.assign cat tagCodec tagsName q

/-- Write `base.eval q` over the tags of `cat`. `base` is the catalog `q` reads. -/
def storeTagsFrom (base cat : Catalog) (q : Query (Nat × String)) : Catalog :=
  Catalog.assignFrom base cat tagCodec tagsName q

/-- One checkpoint of the relvar's rows. -/
def todoCheckpoint (rows : List (Nat × Task)) : ByteArray :=
  ((listCodec rowCodec).save rows).toByteArray

/-- The task at id `i`, when that id is one row. -/
def foundItem (i : Nat) (rows : List (Nat × Task)) : Option Task :=
  foundTask (Catalog.eval Catalog.empty (oneQuery (ofList rows) i))

/-- Todo rows after appending `title`. One evaluation of the whole expression. -/
def postedRows (rows : List (Nat × Task)) (title : String) : List (Nat × Task) :=
  Catalog.eval Catalog.empty (addQuery (ofList rows) title)

/-- Todo rows after marking id `i` done. A missing or already-done item stays. -/
def markedRows (i : Nat) (rows : List (Nat × Task)) : List (Nat × Task) :=
  Catalog.eval Catalog.empty (markQuery (ofList rows) i)

/-- Todo rows after deleting id `i`. A missing id stays, and every other id stays. -/
def deletedRows (i : Nat) (rows : List (Nat × Task)) : List (Nat × Task) :=
  Catalog.eval Catalog.empty (dropQuery (ofList rows) i)

/-- Tag rows after deleting item `i`. A missing item leaves the tags. -/
def deletedTags (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String)) :
    List (Nat × String) :=
  Catalog.eval Catalog.empty (dropTagsOf (ofList rows) (ofList tags) i)

/-- Tag names stored for id `i`, in relvar order. -/
def tagsFor (i : Nat) (tags : List (Nat × String)) : List String :=
  (tags.filter fun p => p.1 == i).map Prod.snd

/-- Tags after inserting `name` on item `i`. A missing item adds nothing. -/
def addedTags (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (name : String) : List (Nat × String) :=
  Catalog.eval Catalog.empty (addTagQuery (ofList rows) (ofList tags) i name)

/-- Tags after deleting `name` from item `i`. A missing item leaves the tags. -/
def removedTags (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (name : String) : List (Nat × String) :=
  Catalog.eval Catalog.empty (removeTagQuery (ofList rows) (ofList tags) i name)

/-- One account. `secret` is the check string the client sent. It is not a hash. -/
structure User where
  name : String
  secret : String
  deriving DecidableEq, Repr

/-- The relvar that stores accounts. -/
def usersName : String := "users"

/-- The relvar that stores the signed-in name. A row is that name. -/
def sessionName : String := "session"

/-- An account is a name and a check string. -/
def userCodec : Codec User :=
  (pairCodec stringCodec stringCodec).map
    (fun p => { name := p.1, secret := p.2 })
    (fun u => (u.name, u.secret))
    (fun _ => rfl)

/-- The account collection. -/
def usersVar : Crud.Relvar User :=
  { name := usersName, codec := userCodec }

/-- The session collection. A row is the signed-in name. -/
def sessionVar : Crud.Relvar String :=
  { name := sessionName, codec := stringCodec }

/-- The live `users` relvar. This is `usersVar.query`. -/
def usersRel : Query User :=
  relvar usersName userCodec

/-- The live `session` relvar. This is `sessionVar.query`. -/
def sessionRel : Query String :=
  relvar sessionName stringCodec

/-- `true` when the account has this name. -/
def nameIs (name : String) : User → Bool :=
  fun u => u.name == name

/-- `true` when the account has this name and this check string. -/
def credential (name secret : String) : User → Bool :=
  fun u => u.name == name && u.secret == secret

/-- `[0]` when `name` is not stored, empty otherwise. -/
def freeName (q : Query User) (name : String) : Query Nat :=
  restrict (count (restrict q (nameIs name))) (fun n => n == 0)

/-- `INSERT` the account when `name` is free. A stored name keeps `q`. -/
def signUpQuery (q : Query User) (name secret : String) : Query User :=
  pick (freeName q name) (insert q { name := name, secret := secret }) q

/-- Replace the session with `name` when exactly one account matches.
A miss keeps `session`. -/
def signInQuery (users : Query User) (session : Query String) (name secret : String) :
    Query String :=
  Crud.whenSingle users (credential name secret)
    (insert (delete session (fun _ => true)) name) session

/-- Accounts stored under `users`. A missing or unreadable relvar is an empty list. -/
def readUsers (cat : Catalog) : List User :=
  Catalog.readList cat userCodec usersName

/-- Names stored under `session`. A missing or unreadable relvar is an empty list. -/
def readSession (cat : Catalog) : List String :=
  Catalog.readList cat stringCodec sessionName

/-- Write `q` over `users`. The expression is read from this catalog. -/
def storeUsers (cat : Catalog) (q : Query User) : Catalog :=
  Catalog.assign cat userCodec usersName q

/-- Write `q` over `session`. The expression is read from this catalog. -/
def storeSession (cat : Catalog) (q : Query String) : Catalog :=
  Catalog.assign cat stringCodec sessionName q

/-- The account with this name and check string, when that restriction is one row. -/
def foundUser (name secret : String) (users : List User) : Option User :=
  match Catalog.eval Catalog.empty (restrict (ofList users) (credential name secret)) with
  | [u] => some u
  | _ => none

/-- Store `signUpQuery` over `users`. The first differing write creates the relvar. -/
def signUp (cat : Catalog) (name secret : String) : Catalog :=
  storeUsers cat (signUpQuery usersRel name secret)

/-- Store `signInQuery` over `session`. The first differing write creates the relvar. -/
def signIn (cat : Catalog) (name secret : String) : Catalog :=
  storeSession cat (signInQuery usersRel sessionRel name secret)

/-- The relvar that stores one user's private items.
A row is that user's index, the owner's name, and the task. -/
def privateName : String := "private"

/-- A private row is an index, an owner, and a task. -/
def privateCodec : Codec (Nat × (String × Task)) :=
  pairCodec natCodec (pairCodec stringCodec taskCodec)

/-- One user's private items. The index belongs to that user. -/
def privateVar : Crud.Relvar (Nat × (String × Task)) :=
  { name := privateName, codec := privateCodec }

/-- The live `private` relvar. This is `privateVar.query`. -/
def privateRel : Query (Nat × (String × Task)) :=
  relvar privateName privateCodec

/-- `true` when the row belongs to `name`. -/
def ownerIs (name : String) : Nat × (String × Task) → Bool :=
  fun p => p.2.1 == name

/-- `true` when the row is `name`'s item `i`. -/
def owned (name : String) (i : Nat) : Nat × (String × Task) → Bool :=
  fun p => p.2.1 == name && p.1 == i

/-- `true` when `name`'s item `i` is still open. -/
def privateOpen (name : String) (i : Nat) (p : Nat × (String × Task)) : Bool :=
  owned name i p && !p.2.2.done

/-- Mark `name`'s open item `i` done. Any other row stays. -/
def markPrivateAt (name : String) (i : Nat) (p : Nat × (String × Task)) :
    Nat × (String × Task) :=
  if privateOpen name i p then
    (p.1, (p.2.1, { p.2.2 with done := true }))
  else
    p

/-- After deleting `name`'s index `i`, that owner's later indexes move down by one. -/
def shiftPrivate (name : String) (i : Nat) (p : Nat × (String × Task)) :
    Nat × (String × Task) :=
  if p.2.1 == name && decide (i < p.1) then (p.1 - 1, p.2) else p

/-- `UNION` one open row for `name`. The next index is how many rows `name` already has. -/
def addPrivateQuery (q : Query (Nat × (String × Task))) (name title : String) :
    Query (Nat × (String × Task)) :=
  union q (extend (count (restrict q (ownerIs name)))
    (fun _ => (name, { title := title, done := false })))

/-- `UPDATE` `name`'s item `i` when that restriction is one row. Otherwise `q` stays. -/
def markPrivateQuery (q : Query (Nat × (String × Task))) (name : String) (i : Nat) :
    Query (Nat × (String × Task)) :=
  Crud.whenSingle q (owned name i) (update q (privateOpen name i) (markPrivateAt name i)) q

/-- `DELETE` `name`'s item `i` and renumber that owner's later rows, when the item is one row. -/
def dropPrivateQuery (q : Query (Nat × (String × Task))) (name : String) (i : Nat) :
    Query (Nat × (String × Task)) :=
  Crud.whenSingle q (owned name i)
    (update (delete q (owned name i))
      (fun p => p.2.1 == name && decide (i < p.1)) (shiftPrivate name i)) q

/-- Private rows. A missing or unreadable relvar is an empty list. -/
def readPrivate (cat : Catalog) : List (Nat × (String × Task)) :=
  Catalog.readList cat privateCodec privateName

/-- Write `q` over `private`. The expression is read from this catalog. -/
def storePrivate (cat : Catalog) (q : Query (Nat × (String × Task))) : Catalog :=
  Catalog.assign cat privateCodec privateName q

/-- `name`'s task at `i`, when that restriction is one row. -/
def foundPrivate (name : String) (i : Nat) (rows : List (Nat × (String × Task))) : Option Task :=
  match Catalog.eval Catalog.empty (restrict (ofList rows) (owned name i)) with
  | [(_, (_, t))] => some t
  | _ => none

/-- `name`'s rows as `(index, task)`, in relvar order. -/
def mine (name : String) (rows : List (Nat × (String × Task))) : List (Nat × Task) :=
  (rows.filter (ownerIs name)).map fun p => (p.1, p.2.2)

/-- Store one open private row for `name`. The first differing write creates the relvar. -/
def addPrivate (cat : Catalog) (name title : String) : Catalog :=
  storePrivate cat (addPrivateQuery privateRel name title)

/-- Store the mark of `name`'s item `i`. A missing item writes nothing. -/
def markPrivate (cat : Catalog) (name : String) (i : Nat) : Catalog :=
  storePrivate cat (markPrivateQuery privateRel name i)

/-- Store the delete of `name`'s item `i`. A missing item writes nothing. -/
def deletePrivate (cat : Catalog) (name : String) (i : Nat) : Catalog :=
  storePrivate cat (dropPrivateQuery privateRel name i)

/-- The task carried by a private row. -/
def taskOfRow (p : Nat × (String × Task)) : Task :=
  p.2.2

/-- The task of `name`'s private item `i`, when that restriction has rows. -/
def ownedTask (q : Query (Nat × (String × Task))) (name : String) (i : Nat) : Query Task :=
  project (restrict q (owned name i)) taskOfRow

/-- One public row: the next public id, and `name`'s private task `i`. -/
def publishRow (todos : Query (Nat × Task)) (priv : Query (Nat × (String × Task)))
    (name : String) (i : Nat) : Query (Nat × Task) :=
  join (atFresh todos) (ownedTask priv name i) (fun _ _ => true)

/-- `UNION` that row onto `todos` when the private item is one row. Otherwise `todos` stays. -/
def publishQuery (todos : Query (Nat × Task)) (priv : Query (Nat × (String × Task)))
    (name : String) (i : Nat) : Query (Nat × Task) :=
  Crud.whenSingle priv (owned name i) (union todos (publishRow todos priv name i)) todos

/-- Public rows after publishing `name`'s private item `i`. One evaluation of the whole expression. -/
def publishedRows (rows : List (Nat × Task)) (priv : List (Nat × (String × Task)))
    (name : String) (i : Nat) : List (Nat × Task) :=
  Catalog.eval Catalog.empty (publishQuery (ofList rows) (ofList priv) name i)

/-- `(name, task)` for public item `i`. -/
def ownerTask (todos : Query (Nat × Task)) (name : String) (i : Nat) : Query (String × Task) :=
  project (oneQuery todos i) (fun p => (name, p.2))

/-- One private row: `name`'s next index, and public item `i`. -/
def concealRow (todos : Query (Nat × Task)) (priv : Query (Nat × (String × Task)))
    (name : String) (i : Nat) : Query (Nat × (String × Task)) :=
  join (count (restrict priv (ownerIs name))) (ownerTask todos name i) (fun _ _ => true)

/-- `UNION` that row onto `priv` when public item `i` is one row. Otherwise `priv` stays. -/
def concealQuery (todos : Query (Nat × Task)) (priv : Query (Nat × (String × Task)))
    (name : String) (i : Nat) : Query (Nat × (String × Task)) :=
  Crud.whenOne todos i (union priv (concealRow todos priv name i)) priv

/-- Move `name`'s private item `i` onto the public list, then drop it from `private`.
A missing item writes nothing. The public id is one past every public id.
Tags are untouched. -/
def publishPrivate (cat : Catalog) (name : String) (i : Nat) : Catalog :=
  storePrivate (storeTodos cat (publishQuery todosRel privateRel name i))
    (dropPrivateQuery privateRel name i)

/-- Move public item `i` into `name`'s private list, then delete it from `todos` and `tags`.
A missing item writes nothing. The private index is how many rows `name` already has. -/
def concealPublic (cat : Catalog) (name : String) (i : Nat) : Catalog :=
  storeTagsFrom cat
    (storeTodos (storePrivate cat (concealQuery todosRel privateRel name i))
      (dropQuery todosRel i))
    (dropTagsOf todosRel tagsRel i)

end Todo
