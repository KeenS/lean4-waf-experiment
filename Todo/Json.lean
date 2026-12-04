/-
JSON documents for the todo catalog.

A document is a `Json` value. It does not see a request, a response, a path,
or a status.
-/

import Todo.Db
import Web.Json

namespace Todo

open Web

/-- One row: its index, title, done flag, and tag names. -/
def rowJson (p : Nat × Task) (names : List String) : Json :=
  .obj [
    ("index", .num (p.1 : Int)),
    ("title", .str p.2.title),
    ("done", .bool p.2.done),
    ("tags", .arr (names.map Json.str))
  ]

/-- The list document. Each row carries the names stored for its index. -/
def rowsJson (rows : List (Nat × Task)) (tags : List (Nat × String)) : Json :=
  .arr (rows.map fun p => rowJson p (tagsFor p.1 tags))

/-- The tag names of one item, in relvar order. -/
def tagsJson (names : List String) : Json :=
  .arr (names.map Json.str)

/-- A request failed. The message is a string field. -/
def errorJson (message : String) : Json :=
  .obj [("error", .str message)]

/-- `POST /api/todos` sends this object. -/
def titleJson (title : String) : Json :=
  .obj [("title", .str title)]

/-- `POST` and `DELETE /api/todos/<i>/tags` send this object. -/
def nameJson (name : String) : Json :=
  .obj [("name", .str name)]

/-- The `title` string of an object, when that field is a string. -/
def titleOf (j : Json) : Option String :=
  j.get "title" >>= Json.asString

/-- The `name` string of an object, when that field is a string. -/
def nameOf (j : Json) : Option String :=
  j.get "name" >>= Json.asString

/-- `POST /api/users` and `POST /api/session` send this object. -/
def credJson (name secret : String) : Json :=
  .obj [("name", .str name), ("secret", .str secret)]

/-- An account in a response. The check string is not a field. -/
def userJson (name : String) : Json :=
  .obj [("name", .str name)]

/-- The `name` and `secret` strings of an object, when both fields are strings. -/
def credOf (j : Json) : Option (String × String) :=
  match j.get "name" >>= Json.asString, j.get "secret" >>= Json.asString with
  | some name, some secret => some (name, secret)
  | _, _ => none

#guard titleOf (titleJson "buy milk") == some "buy milk"
#guard nameOf (nameJson "groceries") == some "groceries"
#guard titleOf (rowJson (0, { title := "buy milk", done := false }) []) == some "buy milk"
#guard Json.parse (Json.render (titleJson "buy milk")) == some (titleJson "buy milk")
#guard credOf (credJson "ada" "s") == some ("ada", "s")
#guard Json.parse (Json.render (credJson "ada" "s")) == some (credJson "ada" "s")

end Todo
