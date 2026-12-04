/-
Content models for the tags in `Html`. `Document`, `Flow`, and `Phrasing` are a
type-level refinement: a parent carries only the children that tag may have.
`html` is a `head` and then a `body`. `head` and `input` have no children.
`h1` and `p` take phrasing. `a` takes text only, so it cannot nest an `a` or an `input`.
`form` takes flow that cannot itself contain a `form`. `toHtml` forgets the index.
`document_wellFormed` is `render_wellFormed` on that tree.
-/

import Web.Html
import Web.Render

namespace Web

/-- `child` may be a direct element child of `parent`. -/
inductive ChildOf : Tag → Tag → Prop where
  | html_head : ChildOf .html .head
  | html_body : ChildOf .html .body
  | body_h1 : ChildOf .body .h1
  | body_p : ChildOf .body .p
  | body_a : ChildOf .body .a
  | body_form : ChildOf .body .form
  | body_input : ChildOf .body .input
  | h1_a : ChildOf .h1 .a
  | h1_input : ChildOf .h1 .input
  | p_a : ChildOf .p .a
  | p_input : ChildOf .p .input
  | form_h1 : ChildOf .form .h1
  | form_p : ChildOf .form .p
  | form_a : ChildOf .form .a
  | form_input : ChildOf .form .input

/-- Where a text node may appear. `html`, `head`, and `input` take none. -/
inductive TextIn : Tag → Prop where
  | body : TextIn .body
  | h1 : TextIn .h1
  | p : TextIn .p
  | a : TextIn .a
  | form : TextIn .form

theorem not_p_in_p (h : ChildOf .p .p) : False := by cases h

theorem not_form_in_form (h : ChildOf .form .form) : False := by cases h

theorem not_a_in_a (h : ChildOf .a .a) : False := by cases h

theorem not_input_in_a (h : ChildOf .a .input) : False := by cases h

theorem not_text_in_head (h : TextIn .head) : False := by cases h

theorem not_text_in_input (h : TextIn .input) : False := by cases h

theorem not_child_of_input (child : Tag) (h : ChildOf .input child) : False := by cases h

theorem not_child_of_head (child : Tag) (h : ChildOf .head child) : False := by cases h

/-- Direct children of `parent` follow `ChildOf` and `TextIn`. -/
def kidsOk : Tag → List Html → Prop
  | _, [] => True
  | parent, .text _ :: rest => TextIn parent ∧ kidsOk parent rest
  | parent, .el child _ grand :: rest =>
      ChildOf parent child ∧ kidsOk child grand ∧ kidsOk parent rest

/-- A document element: `html` with an empty `head` and a `body` whose children fit. -/
def docOk (h : Html) : Prop :=
  ∃ htmlAttrs headAttrs bodyAttrs bodyKids,
    h = .el .html htmlAttrs [.el .head headAttrs [], .el .body bodyAttrs bodyKids] ∧
      kidsOk .body bodyKids

/-- Phrasing: text, an anchor whose children are text, or a void `input`. -/
inductive Phrasing where
  | text : String → Phrasing
  | a : List Attr → List String → Phrasing
  | input : List Attr → Phrasing

/-- Flow under `body` (`true`, `form` allowed) or under `form` (`false`). -/
inductive Flow : Bool → Type where
  | phrasing {b : Bool} : Phrasing → Flow b
  | h1 {b : Bool} : List Attr → List Phrasing → Flow b
  | para {b : Bool} : List Attr → List Phrasing → Flow b
  | form : List Attr → List (Flow false) → Flow true

/-- One page. The `head` slot is attributes only: that tag has no children. -/
inductive Document where
  | page : List Attr → List Attr → List Attr → List (Flow true) → Document

def Phrasing.toHtml : Phrasing → Html
  | .text s => .text s
  | .a attrs texts => .el .a attrs (texts.map Html.text)
  | .input attrs => .el .input attrs []

def Flow.toHtml {b : Bool} : Flow b → Html
  | .phrasing node => node.toHtml
  | .h1 attrs kids => .el .h1 attrs (kids.map Phrasing.toHtml)
  | .para attrs kids => .el .p attrs (kids.map Phrasing.toHtml)
  | .form attrs kids => .el .form attrs (kids.map Flow.toHtml)

def Document.toHtml : Document → Html
  | .page htmlAttrs headAttrs bodyAttrs kids =>
    .el .html htmlAttrs [
      .el .head headAttrs [],
      .el .body bodyAttrs (kids.map Flow.toHtml)
    ]

private theorem texts_ok : (ss : List String) → kidsOk .a (ss.map Html.text)
  | [] => by simp [kidsOk]
  | _ :: ss => by
    simpa [kidsOk] using And.intro TextIn.a (texts_ok ss)

private theorem phrasingList_ok (parent : Tag) (ht : TextIn parent) (ha : ChildOf parent .a)
    (hi : ChildOf parent .input) : (ps : List Phrasing) → kidsOk parent (ps.map Phrasing.toHtml)
  | [] => by simp [kidsOk]
  | node :: ps => by
    have htail := phrasingList_ok parent ht ha hi ps
    cases node with
    | text _ => simpa [Phrasing.toHtml, kidsOk] using And.intro ht htail
    | input _ => simpa [Phrasing.toHtml, kidsOk] using And.intro hi (And.intro trivial htail)
    | a _ ss =>
      simpa [Phrasing.toHtml, kidsOk] using And.intro ha (And.intro (texts_ok ss) htail)

private theorem formList_ok : (fs : List (Flow false)) → kidsOk .form (fs.map Flow.toHtml)
  | [] => by simp [kidsOk]
  | f :: fs => by
    have htail := formList_ok fs
    cases f with
    | phrasing node =>
      cases node with
      | text _ =>
        simpa [Flow.toHtml, Phrasing.toHtml, kidsOk] using And.intro TextIn.form htail
      | input _ =>
        simpa [Flow.toHtml, Phrasing.toHtml, kidsOk] using
          And.intro ChildOf.form_input (And.intro trivial htail)
      | a _ ss =>
        simpa [Flow.toHtml, Phrasing.toHtml, kidsOk] using
          And.intro ChildOf.form_a (And.intro (texts_ok ss) htail)
    | h1 _ ps =>
      simpa [Flow.toHtml, kidsOk] using
        And.intro ChildOf.form_h1
          (And.intro (phrasingList_ok .h1 TextIn.h1 ChildOf.h1_a ChildOf.h1_input ps) htail)
    | para _ ps =>
      simpa [Flow.toHtml, kidsOk] using
        And.intro ChildOf.form_p
          (And.intro (phrasingList_ok .p TextIn.p ChildOf.p_a ChildOf.p_input ps) htail)

private theorem bodyList_ok : (fs : List (Flow true)) → kidsOk .body (fs.map Flow.toHtml)
  | [] => by simp [kidsOk]
  | f :: fs => by
    have htail := bodyList_ok fs
    cases f with
    | phrasing node =>
      cases node with
      | text _ =>
        simpa [Flow.toHtml, Phrasing.toHtml, kidsOk] using And.intro TextIn.body htail
      | input _ =>
        simpa [Flow.toHtml, Phrasing.toHtml, kidsOk] using
          And.intro ChildOf.body_input (And.intro trivial htail)
      | a _ ss =>
        simpa [Flow.toHtml, Phrasing.toHtml, kidsOk] using
          And.intro ChildOf.body_a (And.intro (texts_ok ss) htail)
    | h1 _ ps =>
      simpa [Flow.toHtml, kidsOk] using
        And.intro ChildOf.body_h1
          (And.intro (phrasingList_ok .h1 TextIn.h1 ChildOf.h1_a ChildOf.h1_input ps) htail)
    | para _ ps =>
      simpa [Flow.toHtml, kidsOk] using
        And.intro ChildOf.body_p
          (And.intro (phrasingList_ok .p TextIn.p ChildOf.p_a ChildOf.p_input ps) htail)
    | form _ inner =>
      simpa [Flow.toHtml, kidsOk] using
        And.intro ChildOf.body_form (And.intro (formList_ok inner) htail)

/-- The tree under a `Document` meets `docOk`. -/
theorem document_content (d : Document) : docOk d.toHtml := by
  cases d with
  | page htmlAttrs headAttrs bodyAttrs kids =>
    exact ⟨htmlAttrs, headAttrs, bodyAttrs, kids.map Flow.toHtml, rfl, bodyList_ok kids⟩

/-- Rendering a content-model page stays well-formed. -/
theorem document_wellFormed (d : Document) : WellFormed (render d.toHtml) :=
  render_wellFormed d.toHtml

/-- `s` occurs as a text node under `html`. -/
inductive HasText : Html → String → Prop where
  | text (s : String) : HasText (.text s) s
  | under {tag : Tag} {attrs : List Attr} {kids : List Html} {k : Html} {s : String} :
      k ∈ kids → HasText k s → HasText (.el tag attrs kids) s

theorem phrasing_text_hasText (s : String) : HasText (Phrasing.text s).toHtml s := by
  unfold Phrasing.toHtml
  exact HasText.text s

theorem para_hasText (b : Bool) (attrs : List Attr) (ps : List Phrasing) (p : Phrasing)
    (s : String) (hp : p ∈ ps) (ht : HasText p.toHtml s) :
    HasText (Flow.para (b := b) attrs ps).toHtml s := by
  unfold Flow.toHtml
  exact HasText.under (List.mem_map.mpr ⟨p, hp, rfl⟩) ht

theorem para_head_hasText (b : Bool) (attrs : List Attr) (s : String) (rest : List Phrasing) :
    HasText (Flow.para (b := b) attrs (Phrasing.text s :: rest)).toHtml s :=
  para_hasText b attrs (Phrasing.text s :: rest) (Phrasing.text s) s
    List.mem_cons_self (phrasing_text_hasText s)

/-- A string in a body flow is a text node of the document. -/
theorem document_hasText (htmlAttrs headAttrs bodyAttrs : List Attr)
    (kids : List (Flow true)) (f : Flow true) (s : String)
    (hf : f ∈ kids) (ht : HasText f.toHtml s) :
    HasText (Document.page htmlAttrs headAttrs bodyAttrs kids).toHtml s := by
  unfold Document.toHtml
  exact HasText.under (List.mem_cons_of_mem _ List.mem_cons_self)
    (HasText.under (List.mem_map.mpr ⟨f, hf, rfl⟩) ht)

/-- The example page, as a document: a heading and a paragraph of user text. -/
def contentPage (user : String) : Document :=
  .page [] [] [] [.h1 [] [.text "Example"], .para [] [.text user]]

#guard (contentPage "x").toHtml ==
  .el .html [] [
    .el .head [] [],
    .el .body [] [.el .h1 [] [.text "Example"], .el .p [] [.text "x"]]
  ]
#guard render (contentPage "<script>alert(1)</script>").toHtml =
  "<html><head></head><body><h1>Example</h1><p>&lt;script&gt;alert(1)&lt;/script&gt;</p></body></html>"

end Web
