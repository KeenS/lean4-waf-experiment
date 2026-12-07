# HTML kernel

A page is an inductive value. Every element is balanced because `Html.el` carries its children. User text stays raw in the tree. `render` is the only function that produces HTML bytes, and it escapes that text on the way out.

Modules: `Web/Html.lean`, `Web/Escape.lean`, `Web/Render.lean`, `Web/Content.lean`, `Web/Handler.lean`.

## The tree

```lean
inductive Tag where
  | html | head | body | h1 | p | a | form | input

structure Attr where
  name : String
  value : String

inductive Html where
  | text : String → Html
  | el : Tag → List Attr → List Html → Html
```

`Tag.name` is the lowercase spelling written on the wire. An attribute `value` is raw until render time. `input` is void: the content model gives it no children.

## Escaping

`escapeText` replaces `<`, `>`, and `&`. Every other character stays. `escapeAttr` also replaces `"` and `'`, so the value is safe inside either quote.

`SafeText` is the predicate on the result: no `<` or `>`, and `&` only inside `&lt;`, `&gt;`, or `&amp;`.

```lean
theorem escapeText_no_markup (s : String) : SafeText (escapeText s).toList
theorem escapeAttr_no_markup (s : String) : SafeAttr (escapeAttr s).toList
```

`escapeText_no_lt_gt` and `escapeAttr_no_delim` are the character-wise forms.

## Well-formed output

`WellFormed s` means `Fragment s.toList`. A fragment is a sequence of nodes. A node is escaped text, or one element whose name is a `KnownTag`, whose attributes are `WellAttrs`, and whose interior is a fragment. An attribute name is a non-empty `SafeName`. Attribute values are double-quoted.

```lean
def render (h : Html) : String
theorem render_wellFormed (h : Html) : WellFormed (render h)
theorem render_text (s : String) : render (.text s) = escapeText s
```

So a text node on the wire is `SafeText`. The theorem is about the string that leaves `render`, which is the string `htmlResponse` puts in the body.

## Content models

`Html` allows any tag as a child of any tag. `Document`, `Flow`, and `Phrasing` are the refinement that forbids the combinations the kernel rejects.

| Type | What it holds |
| --- | --- |
| `Phrasing` | Text, an anchor of text, or a void `input`. |
| `Flow true` | Phrasing, `h1`, `p`, or a `form`. This is the body. |
| `Flow false` | The same, with no `form`. This is the interior of a form. |
| `Document` | `html` attributes, `head` attributes, `body` attributes, and `List (Flow true)`. |

`head` and `input` have no children. `a` takes text only, so it cannot contain an `a` or an `input`. `p` cannot contain `p`. `form` cannot contain `form`.

`toHtml` forgets the index and returns `Html`. The refinement is preserved:

```lean
theorem document_content (d : Document) : docOk d.toHtml
theorem document_wellFormed (d : Document) : WellFormed (render d.toHtml)
```

`document_hasText` says a string placed in body flow occurs as a text node of the document. `contentPage` is the example: a heading and a paragraph of user text.

`ChildOf` and `TextIn` are the same rules as a proposition on the unindexed tree. `kidsOk` and `docOk` apply them to a finished `Html` value. `not_p_in_p`, `not_form_in_form`, `not_a_in_a`, `not_input_in_a`, `not_text_in_head`, and `not_text_in_input` are the closed cases.

## On the wire

A handler that returns `Html` does not build the response by hand. `htmlResponse` renders the page and installs the two headers that describe that body.

```lean
def htmlResponse (status : Status) (headers : List Field) (page : Html) : Response
```

The status is the one passed in. Every supplied header is kept except `Content-Type` and `Content-Length`, which this function writes itself.

```lean
theorem htmlResponse_contentType …
  -- lookup Content-Type = text/html; charset=utf-8

theorem htmlResponse_contentLength …
  -- Content-Length = (render page).utf8ByteSize

theorem htmlResponse_wire …
  -- the body bytes are the UTF-8 of `render page`, and those characters are WellFormed
```

`htmlResponse_text_wire` is the text-node case: the body is `escapeText`, so `escapeText_no_markup` applies to what goes on the wire. `serveHtml` runs an `HtmlHandler` (`Request → Html`) and wraps the tree the same way. `serveHtml_wire` and `serveHtml_text_wire` are the same two facts for that wrapper.

`HEAD` is handled one layer up. `Web.Http.onWire` writes `serializeResponse` for every method except `HEAD`, and for `HEAD` it writes `responseHead` and omits the body. The headers, including `Content-Length`, stay.
