/-
Theorems for the todo pages.

A title on the page is text in the tree, and `render` is well-formed.
-/

import Todo.Html
import Web.Content

namespace Todo

open Web

theorem task_hasText (t : Task) : HasText (taskFlow t).toHtml t.title := by
  cases hd : t.done with
  | false =>
    rw [taskFlow, hd]
    exact para_head_hasText true [] t.title []
  | true =>
    rw [taskFlow, hd]
    exact para_head_hasText true [] t.title [Phrasing.text " (done)"]

theorem titles_are_text (items : List Task) (t : Task) (h : t ∈ items) :
    HasText (todoPage items) t.title := by
  unfold todoPage todoDoc
  exact document_hasText [] [] [] (.h1 [] [.text "Todos"] :: items.map taskFlow)
    (taskFlow t) t.title
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, h, rfl⟩))
    (task_hasText t)

theorem page_wellFormed (items : List Task) : WellFormed (render (todoPage items)) := by
  simpa [todoPage] using document_wellFormed (todoDoc items)

theorem tagged_hasText (t : Task) (names : List String) :
    HasText (taskTagged t names).toHtml t.title := by
  unfold taskTagged
  exact para_hasText true []
      ((if t.done then [Phrasing.text t.title, Phrasing.text " (done)"]
        else [Phrasing.text t.title]) ++
        names.map fun name => Phrasing.text (" #" ++ name))
      (Phrasing.text t.title) t.title
      (List.mem_append_left _ (by cases t.done <;> simp))
      (phrasing_text_hasText t.title)

theorem tagName_hasText (t : Task) (names : List String) (name : String)
    (h : name ∈ names) :
    HasText (taskTagged t names).toHtml (" #" ++ name) := by
  unfold taskTagged
  exact para_hasText true []
      ((if t.done then [Phrasing.text t.title, Phrasing.text " (done)"]
        else [Phrasing.text t.title]) ++
        names.map fun n => Phrasing.text (" #" ++ n))
      (Phrasing.text (" #" ++ name)) (" #" ++ name)
      (List.mem_append_right _ (List.mem_map.mpr ⟨name, h, rfl⟩))
      (phrasing_text_hasText (" #" ++ name))

theorem onePage_hasText (t : Task) (names : List String) (name : String)
    (h : name ∈ names) :
    HasText (onePage t names) (" #" ++ name) := by
  unfold onePage oneDoc
  exact document_hasText [] [] []
      [.h1 [] [.text "Todos"], taskTagged t names]
      (taskTagged t names) (" #" ++ name)
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (tagName_hasText t names name h)

theorem view_hasText (rows : List (Nat × Task)) (tags : List (Nat × String))
    (p : Nat × Task) (h : p ∈ rows) :
    HasText (viewPage rows tags) p.2.title := by
  unfold viewPage viewDoc
  exact document_hasText [] [] []
      (.h1 [] [.text "Todos"] :: rows.map fun q => taskTagged q.2 (tagsFor q.1 tags))
      (taskTagged p.2 (tagsFor p.1 tags)) p.2.title
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, h, rfl⟩))
      (tagged_hasText p.2 (tagsFor p.1 tags))

theorem view_wellFormed (rows : List (Nat × Task)) (tags : List (Nat × String)) :
    WellFormed (render (viewPage rows tags)) := by
  simpa [viewPage] using document_wellFormed (viewDoc rows tags)

/-- A title drawn from the page is escaped text. -/
theorem title_escaped (items : List Task) (t : Task) (h : t ∈ items) :
    SafeText (escapeText t.title).toList := by
  have _shown := titles_are_text items t h
  exact escapeText_no_markup t.title

end Todo
