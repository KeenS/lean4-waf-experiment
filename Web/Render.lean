/-
Render an `Html` tree to a string. Tags are balanced by construction.
Text and attribute values are escaped. An attribute whose name is empty or
contains a character outside `[A-Za-z0-9_:-]` is omitted, so the name cannot
break the tag.
-/

import Web.Html
import Web.Escape

namespace Web

/-- A character allowed in an attribute name. -/
inductive NameChar : Char → Prop where
  | alpha {c} : c.isAlpha = true → NameChar c
  | digit {c} : c.isDigit = true → NameChar c
  | hyphen : NameChar '-'
  | under : NameChar '_'
  | colon : NameChar ':'

/-- A non-empty attribute name. -/
inductive SafeName : List Char → Prop where
  | single {c} : NameChar c → SafeName [c]
  | cons {c cs} : NameChar c → SafeName cs → SafeName (c :: cs)

/-- A tag spelling this kernel emits. -/
inductive KnownTag : List Char → Prop where
  | html : KnownTag ['h', 't', 'm', 'l']
  | head : KnownTag ['h', 'e', 'a', 'd']
  | body : KnownTag ['b', 'o', 'd', 'y']
  | h1 : KnownTag ['h', '1']
  | p : KnownTag ['p']
  | a : KnownTag ['a']
  | form : KnownTag ['f', 'o', 'r', 'm']
  | input : KnownTag ['i', 'n', 'p', 'u', 't']

def isNameChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || decide (c = '-') || decide (c = '_') || decide (c = ':')

def nameOkTail : List Char → Bool
  | [] => true
  | c :: cs => isNameChar c && nameOkTail cs

/-- `true` when `cs` is a non-empty safe attribute name. -/
def nameOk : List Char → Bool
  | [] => false
  | c :: cs => isNameChar c && nameOkTail cs

def renderOneAttr (name value : List Char) : List Char :=
  ' ' :: (name ++ '=' :: '"' :: (value ++ ['"']))

/-- Attribute list between a tag name and the closing `>`. -/
inductive WellAttrs : List Char → Prop where
  | nil : WellAttrs []
  | cons {name value rest} :
      SafeName name →
      SafeAttr value →
      WellAttrs rest →
      WellAttrs (renderOneAttr name value ++ rest)

def renderElem (name attrs inner : List Char) : List Char :=
  '<' :: (name ++ attrs ++ ['>'] ++ inner ++ ['<', '/'] ++ name ++ ['>'])

mutual
/-- One text node or one element. -/
inductive Node : List Char → Prop where
  | text {cs} : SafeText cs → Node cs
  | el {name attrs inner} :
      KnownTag name →
      WellAttrs attrs →
      Fragment inner →
      Node (renderElem name attrs inner)

/-- A sequence of nodes. `WellFormed` is this predicate on the rendered characters. -/
inductive Fragment : List Char → Prop where
  | nil : Fragment []
  | cat {a b} : Node a → Fragment b → Fragment (a ++ b)
end

def WellFormed (s : String) : Prop := Fragment s.toList

private theorem isNameChar_spec (c : Char) (h : isNameChar c = true) : NameChar c := by
  simp only [isNameChar, Bool.or_eq_true_iff, decide_eq_true_eq] at h
  rcases h with (((hα | hδ) | hhy) | hus) | hco
  · exact NameChar.alpha hα
  · exact NameChar.digit hδ
  · exact hhy ▸ NameChar.hyphen
  · exact hus ▸ NameChar.under
  · exact hco ▸ NameChar.colon

private theorem nameOk_safe : (cs : List Char) → nameOk cs = true → SafeName cs
  | [], h => by simp [nameOk] at h
  | [c], h => by
    simp only [nameOk, nameOkTail, Bool.and_true] at h
    exact SafeName.single (isNameChar_spec c h)
  | c :: d :: cs, h => by
    simp only [nameOk, nameOkTail, Bool.and_eq_true_iff] at h
    obtain ⟨hc, hd, ht⟩ := h
    have htail : nameOk (d :: cs) = true := by
      simp only [nameOk, Bool.and_eq_true_iff]
      exact ⟨hd, ht⟩
    exact SafeName.cons (isNameChar_spec c hc) (nameOk_safe (d :: cs) htail)

private def renderAttrName (name value : List Char) : List Char :=
  if nameOk name = true then renderOneAttr name value else []

private def renderAttr (a : Attr) : List Char :=
  renderAttrName a.name.toList (escapeAttr a.value).toList

private def renderAttrs : List Attr → List Char
  | [] => []
  | a :: as => renderAttr a ++ renderAttrs as

private theorem renderAttrName_cons (name value rest : List Char) (hv : SafeAttr value)
    (hr : WellAttrs rest) : WellAttrs (renderAttrName name value ++ rest) := by
  unfold renderAttrName
  split
  · rename_i h
    exact WellAttrs.cons (nameOk_safe name h) hv hr
  · simp only [List.nil_append]
    exact hr

private theorem renderAttr_cons (a : Attr) {rest : List Char} (hr : WellAttrs rest) :
    WellAttrs (renderAttr a ++ rest) := by
  unfold renderAttr
  exact renderAttrName_cons a.name.toList (escapeAttr a.value).toList rest
    (escapeAttr_no_markup a.value) hr

private theorem renderAttrs_wf : (as : List Attr) → WellAttrs (renderAttrs as)
  | [] => WellAttrs.nil
  | a :: as => renderAttr_cons a (renderAttrs_wf as)

private theorem Tag.known : (t : Tag) → KnownTag t.name.toList
  | .html => by
    have h : "html".toList = ['h', 't', 'm', 'l'] := by native_decide
    exact h ▸ KnownTag.html
  | .head => by
    have h : "head".toList = ['h', 'e', 'a', 'd'] := by native_decide
    exact h ▸ KnownTag.head
  | .body => by
    have h : "body".toList = ['b', 'o', 'd', 'y'] := by native_decide
    exact h ▸ KnownTag.body
  | .h1 => by
    have h : "h1".toList = ['h', '1'] := by native_decide
    exact h ▸ KnownTag.h1
  | .p => by
    have h : "p".toList = ['p'] := by native_decide
    exact h ▸ KnownTag.p
  | .a => by
    have h : "a".toList = ['a'] := by native_decide
    exact h ▸ KnownTag.a
  | .form => by
    have h : "form".toList = ['f', 'o', 'r', 'm'] := by native_decide
    exact h ▸ KnownTag.form
  | .input => by
    have h : "input".toList = ['i', 'n', 'p', 'u', 't'] := by native_decide
    exact h ▸ KnownTag.input

mutual

private def renderHtml : Html → List Char
  | .text s => (escapeText s).toList
  | .el tag attrs kids =>
    renderElem tag.name.toList (renderAttrs attrs) (renderForest kids)

private def renderForest : List Html → List Char
  | [] => []
  | h :: hs => renderHtml h ++ renderForest hs

end

mutual

private theorem renderHtml_node : (h : Html) → Node (renderHtml h)
  | .text s => Node.text (escapeText_no_markup s)
  | .el tag attrs kids =>
    Node.el (Tag.known tag) (renderAttrs_wf attrs) (renderForest_wf kids)

private theorem renderForest_wf : (hs : List Html) → Fragment (renderForest hs)
  | [] => Fragment.nil
  | h :: hs => Fragment.cat (renderHtml_node h) (renderForest_wf hs)

end

/-- The only way to produce HTML bytes. -/
def render (h : Html) : String :=
  String.ofList (renderHtml h)

theorem render_wellFormed (h : Html) : WellFormed (render h) := by
  unfold WellFormed render
  rw [String.toList_ofList, ← List.append_nil (renderHtml h)]
  exact Fragment.cat (renderHtml_node h) Fragment.nil

/-- A text node renders as `escapeText`, so `escapeText_no_markup` is that text. -/
theorem render_text (s : String) : render (.text s) = escapeText s := by
  unfold render renderHtml
  exact String.ofList_toList

#guard render (.text "<script>alert(1)</script>") = "&lt;script&gt;alert(1)&lt;/script&gt;"
#guard render (.el .p [] [.text "a<b&c"]) = "<p>a&lt;b&amp;c</p>"
#guard render (.el .a [⟨"href", "x\"y"⟩] [.text "go"]) = "<a href=\"x&quot;y\">go</a>"
#guard render (.el .p [⟨"bad name", "x"⟩, ⟨"id", "ok"⟩] []) = "<p id=\"ok\"></p>"

end Web
