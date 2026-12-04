/-
The todo application.

`Todo.Db` is the catalog: codecs, queries, and the rows a relvar stores.
`Todo.Logic` is the commands and the verdict for a decoded value, including an account, a session, that user's private items, and converting one item between that private list and the public todos. `Todo.Html` is the pages. `Todo.Json` is the
JSON documents. `Todo.Http` is paths and the `App`.
-/

import Todo.Db
import Todo.Http
