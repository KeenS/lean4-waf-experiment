/-
Theorems for the todo application.

`Todo.ProofDb` is the catalog and the rows a command stores.
`Todo.ProofLogic` is the commands and the verdict for a decoded value, including an account, a session, that user's private items, and converting one item between that private list and the public todos.
`Todo.ProofHtml` is the pages.
`Todo.ProofAct` is the catalog each handler returns (`handlerCat`).
`Todo.ProofHttp` is paths, the JSON routes, and the `App`.
`Todo.ProofStep` is the row facts the page file may use (`stepRows`).
`Todo.ProofFile` is the page file after init, one step, and a run.
-/

import Todo.ProofDb
import Todo.ProofLogic
import Todo.ProofHtml
import Todo.ProofAct
import Todo.ProofHttp
import Todo.ProofStep
import Todo.ProofFile
