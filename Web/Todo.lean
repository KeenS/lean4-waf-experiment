/-
A todo list as an `App`. The state is a list of items.
Routes are paths the framework parses:
`GET` and `HEAD /todos` render the list,
`POST /todos` appends one open item from the UTF-8 body,
`PUT /todos/<i>` marks that item done.
Invalid UTF-8 changes nothing. The same `PUT` twice leaves the same list as one,
and a done flag stays done for the rest of a run.
The handlers receive the parsed index. They do not read the path string.
-/

import Web.App
import Web.Content
import Web.Handler
import Web.Router

namespace Web

open Http

/-- One item. `done` starts false and is only ever set true. -/
structure Task where
  title : String
  done : Bool
  deriving DecidableEq, Repr, BEq

/-- Mark item `i` done. A missing index leaves the list as it is. -/
def setDone : Nat → List Task → List Task
  | _, [] => []
  | 0, t :: ts => { t with done := true } :: ts
  | n + 1, t :: ts => t :: setDone n ts

theorem setDone_length (i : Nat) (items : List Task) :
    (setDone i items).length = items.length := by
  induction items generalizing i with
  | nil => simp [setDone]
  | cons _ ts ih =>
    cases i with
    | zero => rfl
    | succ n => simp [setDone, ih n]

theorem setDone_idem (i : Nat) (items : List Task) :
    setDone i (setDone i items) = setDone i items := by
  induction items generalizing i with
  | nil => simp [setDone]
  | cons _ ts ih =>
    cases i with
    | zero => rfl
    | succ n => simp [setDone, ih n]

theorem setDone_get_same (i : Nat) (items : List Task) (hi : i < items.length) :
    (setDone i items)[i]? = some { items[i] with done := true } := by
  induction items generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero => simp [setDone]
    | succ n =>
      simp [setDone]
      exact ih n (Nat.succ_lt_succ_iff.mp hi)

theorem setDone_get_other (i j : Nat) (items : List Task) (hne : i ≠ j) :
    (setDone j items)[i]? = items[i]? := by
  induction items generalizing i j with
  | nil => simp [setDone]
  | cons t ts ih =>
    cases j with
    | zero =>
      cases i with
      | zero => exact absurd rfl hne
      | succ n => simp [setDone]
    | succ m =>
      cases i with
      | zero => simp [setDone]
      | succ n =>
        simp [setDone]
        exact ih n m (by simpa using hne)

/-- Item `i` exists and is done. -/
def doneAt (items : List Task) (i : Nat) : Prop :=
  ∃ t, items[i]? = some t ∧ t.done = true

theorem setDone_keeps_done (j i : Nat) (items : List Task) (h : doneAt items i) :
    doneAt (setDone j items) i := by
  obtain ⟨t, ht, hd⟩ := h
  have hi : i < items.length := (List.getElem?_eq_some_iff.mp ht).1
  by_cases hij : i = j
  · subst hij
    exact ⟨{ items[i] with done := true }, setDone_get_same i items hi, rfl⟩
  · exact ⟨t, (setDone_get_other i j items hij).trans ht, hd⟩

/-- Append one open item. -/
def addTitle (items : List Task) (title : String) : List Task :=
  items ++ [{ title := title, done := false }]

theorem add_keeps_done (items : List Task) (i : Nat) (title : String)
    (h : doneAt items i) : doneAt (addTitle items title) i := by
  obtain ⟨t, ht, hd⟩ := h
  have hi : i < items.length := (List.getElem?_eq_some_iff.mp ht).1
  exact ⟨t, by simp [addTitle, List.getElem?_append_left hi, ht], hd⟩

/-- One paragraph. A done item keeps its title and then the literal ` (done)`. -/
def taskFlow (t : Task) : Flow true :=
  if t.done then
    .para [] [.text t.title, .text " (done)"]
  else
    .para [] [.text t.title]

/-- Heading `Todos`, then one paragraph per item. -/
def todoDoc (items : List Task) : Document :=
  .page [] [] [] (.h1 [] [.text "Todos"] :: items.map taskFlow)

def todoPage (items : List Task) : Html :=
  (todoDoc items).toHtml

/-- A string occurs as a text node. -/
inductive HasText : Html → String → Prop where
  | text (s : String) : HasText (.text s) s
  | under {tag : Tag} {attrs : List Attr} {kids : List Html} {k : Html} {s : String} :
      k ∈ kids → HasText k s → HasText (.el tag attrs kids) s

theorem task_hasText (t : Task) : HasText (taskFlow t).toHtml t.title := by
  cases t with
  | mk title done =>
    cases done
    · simp [taskFlow, Flow.toHtml, Phrasing.toHtml]
      exact HasText.under (List.Mem.head _) (HasText.text title)
    · simp [taskFlow, Flow.toHtml, Phrasing.toHtml]
      exact HasText.under (List.Mem.head _) (HasText.text title)

theorem titles_are_text (items : List Task) (t : Task) (h : t ∈ items) :
    HasText (todoPage items) t.title := by
  have hitem : (taskFlow t).toHtml ∈ (items.map taskFlow).map Flow.toHtml :=
    List.mem_map.mpr ⟨taskFlow t, List.mem_map.mpr ⟨t, h, rfl⟩, rfl⟩
  have hbody : (taskFlow t).toHtml ∈
      (.h1 [] [.text "Todos"] :: items.map taskFlow).map Flow.toHtml := by
    rw [List.map_cons]
    exact List.mem_cons_of_mem _ hitem
  exact HasText.under (List.mem_cons_of_mem _ (List.Mem.head _))
    (HasText.under hbody (task_hasText t))

theorem page_wellFormed (items : List Task) : WellFormed (render (todoPage items)) := by
  simpa [todoPage] using document_wellFormed (todoDoc items)

/-- A title drawn from the page is escaped text. -/
theorem title_escaped (items : List Task) (t : Task) (h : t ∈ items) :
    SafeText (escapeText t.title).toList := by
  have _shown := titles_are_text items t h
  exact escapeText_no_markup t.title

theorem utf8_round (s : String) : String.fromUTF8? s.toByteArray = some s := by
  have h : s.toByteArray.IsValidUTF8 := s.isValidUTF8
  simp [String.fromUTF8?, String.fromUTF8, h]

def readPage (items : List Task) : List Task × Response :=
  (items, htmlResponse Status.ok [] (todoPage items))

def postStep (items : List Task) (body : ByteArray) : List Task × Response :=
  match String.fromUTF8? body with
  | none => (items, htmlResponse Status.badRequest [] (todoPage items))
  | some title =>
    let items' := addTitle items title
    (items', htmlResponse Status.ok [] (todoPage items'))

/-- `PUT /todos/<i>` sets that item done when `i` is in range, and leaves the list alone otherwise. -/
def markDone (i : Nat) (items : List Task) : List Task × Response :=
  if i < items.length then
    let items' := setDone i items
    (items', htmlResponse Status.ok [] (todoPage items'))
  else
    (items, htmlResponse Status.notFound [] (todoPage items))

theorem markDone_idem (i : Nat) (items : List Task) :
    (markDone i (markDone i items).1).1 = (markDone i items).1 := by
  by_cases hi : i < items.length
  · have hlen : i < (setDone i items).length := by
      rw [setDone_length i items]
      exact hi
    simp [markDone, hi, hlen, setDone_idem]
  · simp [markDone, hi]

/-- No route matched. The list is unchanged. -/
def miss (items : List Task) : List Task × Response :=
  (items, htmlResponse Status.notFound [] (todoPage items))

private theorem todosOk : segOk "todos" = true := by native_decide

/-- `GET`, `HEAD`, and `POST /todos`. -/
def todoListPath : Path Unit :=
  .lit "todos" todosOk .root

/-- `PUT /todos/<i>`. The framework parses `i` as a `Nat`. -/
def todoItemPath : Path (Nat × Unit) :=
  .lit "todos" todosOk (.nat "i" .root)

def getTodos : Endpoint (List Task) Unit where
  method := .get
  path := todoListPath
  handle := fun _ _ items => readPage items

def headTodos : Endpoint (List Task) Unit where
  method := .head
  path := todoListPath
  handle := fun _ _ items => readPage items

def postTodos : Endpoint (List Task) Unit where
  method := .post
  path := todoListPath
  handle := fun _ req items => postStep items req.body

def putTodo : Endpoint (List Task) (Nat × Unit) where
  method := .put
  path := todoItemPath
  handle := fun (i, _) _ items => markDone i items

def todoEndpoints : Endpoints (List Task) :=
  .cons getTodos (.cons headTodos (.cons postTodos (.cons putTodo .nil)))

def todoStep (req : Request) (items : List Task) : List Task × Response :=
  dispatchOr todoEndpoints (fun _ items => miss items) req items

/-- The todo list. It starts empty. -/
def todo : App (List Task) where
  init := []
  step := todoStep

theorem todo_init : todo.init = [] := rfl

/-- What `dispatch` returns for each method. The path match is the framework's parse. -/
theorem todo_dispatch (req : Request) (items : List Task) :
    dispatch todoEndpoints req items =
      if req.method = .get then
        (matchSegs todoListPath (splitAbs req.target.path)).map fun _ => readPage items
      else if req.method = .head then
        (matchSegs todoListPath (splitAbs req.target.path)).map fun _ => readPage items
      else if req.method = .post then
        (matchSegs todoListPath (splitAbs req.target.path)).map fun _ => postStep items req.body
      else
        (matchSegs todoItemPath (splitAbs req.target.path)).map fun p => markDone p.1 items := by
  rcases req with ⟨method, target, headers, body⟩
  cases method with
  | get =>
    simp [todoEndpoints, dispatch, getTodos, headTodos, postTodos, putTodo]
    cases matchSegs todoListPath (splitAbs target.path) <;> rfl
  | head =>
    simp [todoEndpoints, dispatch, getTodos, headTodos, postTodos, putTodo]
    cases matchSegs todoListPath (splitAbs target.path) <;> rfl
  | post =>
    simp [todoEndpoints, dispatch, getTodos, headTodos, postTodos, putTodo]
    cases matchSegs todoListPath (splitAbs target.path) <;> rfl
  | put =>
    simp [todoEndpoints, dispatch, getTodos, headTodos, postTodos, putTodo]
    cases matchSegs todoItemPath (splitAbs target.path) <;> rfl

theorem post_adds (items : List Task) (title : String) :
    (todo.step (onPath .post todoListPath () title.toByteArray) items).1 =
      addTitle items title := by
  have hlist : matchSegs todoListPath (splitAbs (renderPath todoListPath ())) = some () := by
    simp [split_renderPath, match_render]
  simp [todo, todoStep, dispatchOr, todo_dispatch, onPath, hlist, postStep, utf8_round, addTitle]

theorem post_invalid (items : List Task) (body : ByteArray)
    (h : String.fromUTF8? body = none) :
    (todo.step (onPath .post todoListPath () body) items).1 = items := by
  have hlist : matchSegs todoListPath (splitAbs (renderPath todoListPath ())) = some () := by
    simp [split_renderPath, match_render]
  simp [todo, todoStep, dispatchOr, todo_dispatch, onPath, hlist, postStep, h]

theorem get_page (items : List Task) :
    (todo.step (onPath .get todoListPath () ByteArray.empty) items).1 = items ∧
      (todo.step (onPath .get todoListPath () ByteArray.empty) items).2 =
        htmlResponse Status.ok [] (todoPage items) := by
  have hlist : matchSegs todoListPath (splitAbs (renderPath todoListPath ())) = some () := by
    simp [split_renderPath, match_render]
  simp [todo, todoStep, dispatchOr, todo_dispatch, onPath, hlist, readPage]

/-- `PUT /todos/<i>` marks item `i` done when it exists. -/
theorem put_marks (items : List Task) (i : Nat) (hi : i < items.length) :
    (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) items).1 =
      setDone i items := by
  have hitem : matchSegs todoItemPath (splitAbs (renderPath todoItemPath (i, ()))) =
      some (i, ()) := by
    simp [split_renderPath, match_render]
  simp [todo, todoStep, dispatchOr, todo_dispatch, onPath, hitem, markDone, hi]

/-- `PUT /todos/<i>` leaves the list alone when `i` is past the end. -/
theorem put_miss (items : List Task) (i : Nat) (hi : items.length ≤ i) :
    (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) items).1 = items := by
  have hlt : ¬ i < items.length := Nat.not_lt_of_ge hi
  have hitem : matchSegs todoItemPath (splitAbs (renderPath todoItemPath (i, ()))) =
      some (i, ()) := by
    simp [split_renderPath, match_render]
  simp [todo, todoStep, dispatchOr, todo_dispatch, onPath, hitem, markDone, hlt]

theorem todo_put_idempotent : Idempotent todo .put := by
  intro items req hm
  cases hp : matchSegs todoItemPath (splitAbs req.target.path) with
  | none =>
    simp [todo, todoStep, dispatchOr, todo_dispatch, hm, hp, miss]
  | some params =>
    cases params with
    | mk j u =>
      cases u
      simp [todo, todoStep, dispatchOr, todo_dispatch, hm, hp, markDone_idem]

/-- A read does not change the list. -/
theorem read_keeps (items : List Task) (req : Request)
    (hm : req.method = .get ∨ req.method = .head) :
    (todo.step req items).1 = items := by
  cases hm with
  | inl hget =>
    cases hp : matchSegs todoListPath (splitAbs req.target.path) with
    | some _ =>
      simp [todo, todoStep, dispatchOr, todo_dispatch, hget, hp, readPage]
    | none =>
      simp [todo, todoStep, dispatchOr, todo_dispatch, hget, hp, miss]
  | inr hhead =>
    cases hp : matchSegs todoListPath (splitAbs req.target.path) with
    | some _ =>
      simp [todo, todoStep, dispatchOr, todo_dispatch, hhead, hp, readPage]
    | none =>
      simp [todo, todoStep, dispatchOr, todo_dispatch, hhead, hp, miss]

theorem step_keeps_done (req : Request) (items : List Task) (i : Nat)
    (h : doneAt items i) : doneAt (todo.step req items).1 i := by
  cases hm : req.method with
  | get =>
    simpa [read_keeps items req (Or.inl hm)] using h
  | head =>
    simpa [read_keeps items req (Or.inr hm)] using h
  | post =>
    cases hp : matchSegs todoListPath (splitAbs req.target.path) with
    | none =>
      simpa [todo, todoStep, dispatchOr, todo_dispatch, hm, hp, miss] using h
    | some _ =>
      cases hd : String.fromUTF8? req.body with
      | none =>
        simpa [todo, todoStep, dispatchOr, todo_dispatch, hm, hp, hd, postStep] using h
      | some title =>
        have hstep : (todo.step req items).1 = addTitle items title := by
          simp [todo, todoStep, dispatchOr, todo_dispatch, hm, hp, hd, postStep]
        simpa [hstep] using add_keeps_done items i title h
  | put =>
    cases hp : matchSegs todoItemPath (splitAbs req.target.path) with
    | none =>
      simpa [todo, todoStep, dispatchOr, todo_dispatch, hm, hp, miss] using h
    | some params =>
      cases params with
      | mk j u =>
        cases u
        by_cases hj : j < items.length
        · have hstep : (todo.step req items).1 = setDone j items := by
            simp [todo, todoStep, dispatchOr, todo_dispatch, hm, hp, markDone, hj]
          simpa [hstep] using setDone_keeps_done j i items h
        · simpa [todo, todoStep, dispatchOr, todo_dispatch, hm, hp, markDone, hj] using h

/-- A done item stays done through every later request. -/
theorem done_sticks (items : List Task) (i : Nat) (h : doneAt items i)
    (reqs : List Request) : doneAt (run todo items reqs).1 i :=
  run_ind todo (fun s => doneAt s i) (fun req s hs => step_keeps_done req s i hs)
    items h reqs

/-- `GET /todos` after `POST /todos` renders the list that ends with that open item. -/
theorem get_after_post (items : List Task) (title : String) :
    let added := addTitle items title
    let posted := todo.step (onPath .post todoListPath () title.toByteArray) items
    posted.1 = added ∧
      (todo.step (onPath .get todoListPath () ByteArray.empty) posted.1).2.body =
        (render (todoPage added)).toByteArray ∧
      WellFormed (render (todoPage added)) ∧
      HasText (todoPage added) title := by
  refine ⟨post_adds items title, ?_, page_wellFormed (addTitle items title), ?_⟩
  · have hget := get_page (addTitle items title)
    have hpost := post_adds items title
    simp [hpost, hget, htmlResponse]
  · exact titles_are_text (addTitle items title) { title := title, done := false }
      (by simp [addTitle])

#guard todo.init == []
#guard (onPath .put todoItemPath (0, ()) ByteArray.empty).target.path == "/todos/0"
#guard (todo.step (onPath .post todoListPath () "buy milk".toByteArray) todo.init).1 ==
  [{ title := "buy milk", done := false }]
#guard (todo.step (Request.post Target.root "buy milk".toByteArray) []).1 == []
#guard (todo.step (onPath .put todoItemPath (0, ()) ByteArray.empty)
    (todo.step (onPath .post todoListPath () "buy milk".toByteArray) []).1).1 ==
  [{ title := "buy milk", done := true }]
#guard render (todoPage [{ title := "<script>alert(1)</script>", done := false }]) =
  "<html><head></head><body><h1>Todos</h1><p>&lt;script&gt;alert(1)&lt;/script&gt;</p></body></html>"
#guard render (todoPage [{ title := "buy milk", done := true }]) =
  "<html><head></head><body><h1>Todos</h1><p>buy milk (done)</p></body></html>"

end Web
