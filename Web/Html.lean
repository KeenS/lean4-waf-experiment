/-
The HTML kernel. A page is an inductive value, so every element is balanced.
User text stays raw in the tree; only `render` produces HTML bytes.
-/

namespace Web

/-- Element names this kernel can emit. -/
inductive Tag where
  | html
  | head
  | body
  | h1
  | p
  | a
  | form
  | input
  deriving DecidableEq, Repr, BEq

/-- Lowercase spelling used on the wire. -/
def Tag.name : Tag → String
  | .html => "html"
  | .head => "head"
  | .body => "body"
  | .h1 => "h1"
  | .p => "p"
  | .a => "a"
  | .form => "form"
  | .input => "input"

instance : ToString Tag where
  toString := Tag.name

/-- An attribute. `value` is raw and is escaped at render time. -/
structure Attr where
  name : String
  value : String
  deriving DecidableEq, Repr, BEq

/-- A balanced fragment. `text` holds raw user text; `el` is one element and its children. -/
inductive Html where
  | text : String → Html
  | el : Tag → List Attr → List Html → Html
  deriving Repr, BEq

end Web
