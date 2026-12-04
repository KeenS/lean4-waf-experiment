/-
Pages for the todo catalog.

A page is a `Document`. It does not see a request, a response, a path,
or a status.
-/

import Todo.Db
import Web.Content

namespace Todo

open Web

/-- One paragraph. A done item keeps its title and then the literal ` (done)`. -/
def taskFlow (t : Task) : Flow true :=
  if t.done then
    .para [] [.text t.title, .text " (done)"]
  else
    .para [] [.text t.title]

/-- The same paragraph, then ` # name` for each tag. No names is `taskFlow`. -/
def taskTagged (t : Task) (names : List String) : Flow true :=
  .para [] (
    (if t.done then [.text t.title, .text " (done)"] else [.text t.title]) ++
      names.map fun name => .text (" #" ++ name))

/-- Heading `Todos`, then one paragraph per item. -/
def todoDoc (items : List Task) : Document :=
  .page [] [] [] (.h1 [] [.text "Todos"] :: items.map taskFlow)

def todoPage (items : List Task) : Html :=
  (todoDoc items).toHtml

/-- The list page, with each item's tags drawn from `tags`. -/
def viewDoc (rows : List (Nat × Task)) (tags : List (Nat × String)) : Document :=
  .page [] [] []
    (.h1 [] [.text "Todos"] ::
      rows.map fun p => taskTagged p.2 (tagsFor p.1 tags))

def viewPage (rows : List (Nat × Task)) (tags : List (Nat × String)) : Html :=
  (viewDoc rows tags).toHtml

/-- One item and its tags. -/
def oneDoc (t : Task) (names : List String) : Document :=
  .page [] [] [] [.h1 [] [.text "Todos"], taskTagged t names]

def onePage (t : Task) (names : List String) : Html :=
  (oneDoc t names).toHtml

#guard render (todoPage [{ title := "<script>alert(1)</script>", done := false }]) =
  "<html><head></head><body><h1>Todos</h1><p>&lt;script&gt;alert(1)&lt;/script&gt;</p></body></html>"
#guard render (todoPage [{ title := "buy milk", done := true }]) =
  "<html><head></head><body><h1>Todos</h1><p>buy milk (done)</p></body></html>"

end Todo
