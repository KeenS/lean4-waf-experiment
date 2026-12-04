/-
The rows and the step the page-file proofs may use.

`run` is `todo.step = serve`. `readable` is a decoded `todos` relvar after
`run` from `todo.init`. The other fields are the row facts a snapshot
corollary rewrites. This file does not mention `Filed`.
-/

import Todo.ProofHttp

namespace Todo

open Web
open Web.Http
open Web.Rel

/-- Rows after one step, for the page-file layer. -/
structure StepRows where
  init : todo.init = Catalog.write Catalog.empty rowCodec todosName
    (ofList ([] : List (Nat × Task)))
  run : ∀ (req : Request) (cat : Catalog), todo.step req cat = serve req cat
  readable : ∀ (reqs : List Request),
    ∃ rows, readTodos (Web.run todo todo.init reqs).1 = some rows
  keeps : ∀ (req : Request) (cat : Catalog) (rows : List (Nat × Task)),
    readTodos cat = some rows → req.method = .get ∨ req.method = .head →
      (todo.step req cat).1 = cat
  postAdds : ∀ (title : String) (cat : Catalog) (rows : List (Nat × Task)),
    readTodos cat = some rows → indexed rows →
      readTodos (todo.step (onPath .post todoListPath () title.toByteArray) cat).1 =
        some (rows ++ [(rows.length, { title := title, done := false })])
  putMarks : ∀ (cat : Catalog) (rows : List (Nat × Task)) (i : Nat),
    readTodos cat = some rows → indexed rows →
      readTodos (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 =
        some (rows.map (markAt i))
  putMiss : ∀ (cat : Catalog) (rows : List (Nat × Task)) (i : Nat),
    readTodos cat = some rows → indexed rows → rows.length ≤ i →
      (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 = cat
  putDone : ∀ (cat : Catalog) (rows : List (Nat × Task)) (i : Nat),
    readTodos cat = some rows → indexed rows → doneAt rows i →
      (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 = cat
  deleteRemoves : ∀ (cat : Catalog) (rows : List (Nat × Task)) (i : Nat),
    readTodos cat = some rows → indexed rows → i < rows.length →
      readTodos (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1 =
        some (rows.eraseIdx i) ∧
        tasksOf (rows.eraseIdx i) = (tasksOf rows).eraseIdx i
  deleteMiss : ∀ (cat : Catalog) (rows : List (Nat × Task)) (i : Nat),
    readTodos cat = some rows → indexed rows → rows.length ≤ i →
      (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1 = cat
  postInvalid : ∀ (req : Request) (cat : Catalog) (rows : List (Nat × Task)),
    readTodos cat = some rows → req.method = .post →
      matchSegs todoListPath (splitAbs req.target.path) = some () →
        String.fromUTF8? req.body = none →
          (todo.step req cat).1 = cat
  postRoot : ∀ (body : ByteArray) (cat : Catalog) (rows : List (Nat × Task)),
    readTodos cat = some rows →
      (todo.step (Request.post Target.root body) cat).1 = cat

/-- The proved rows of `todo`. -/
theorem stepRows : StepRows where
  init := todo_init
  run := step_run
  readable := app_readable
  keeps := read_keeps
  postAdds := post_adds
  putMarks := put_marks
  putMiss := put_miss
  putDone := put_done_keeps
  deleteRemoves := delete_removes
  deleteMiss := delete_miss
  postInvalid := post_invalid
  postRoot := post_root

end Todo
