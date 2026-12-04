/-
Theorems for paths and the todo `App`.

`serve` matches one resource and returns the next catalog. A handler decodes
the body, asks `Todo.Logic` for the next catalog and a `Verdict`, then reads
the catalog for the page. `POST /api/private/<i>/public` and
`PUT /api/todos/<i>/private` move one item between that user's private list
and the public todos. Page facts are `Todo.ProofHtml`. Query facts are
`Todo.ProofDb`. Command facts are `Todo.ProofLogic`.
-/

import Todo.Http
import Todo.ProofDb
import Todo.ProofHtml
import Todo.ProofLogic

namespace Todo

open Web
open Web.Http
open Web.Rel

theorem utf8_round (s : String) : String.fromUTF8? s.toByteArray = some s :=
  fromUTF8_toByteArray s

/-- The catalog `markDone` stores. -/
theorem markDone_fst (i : Nat) (cat : Catalog) :
    (markDone i cat).1 = markTodo cat i := by
  unfold markDone
  exact putTodo_fst cat i

theorem markDone_rows (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hi : indexed rows) (i : Nat) :
    readTodos (markDone i cat).1 = some (rows.map (markAt i)) := by
  rw [markDone_fst, read_markTodo cat rows i h, markedRows_rows rows hi i]

/-- Marking the same index twice stores the first catalog. -/
theorem markDone_idem (i : Nat) (cat : Catalog) :
    (markDone i (markDone i cat).1).1 = (markDone i cat).1 := by
  rw [markDone_fst, markDone_fst]
  exact markTodo_idem i cat

theorem readOne_fst (i : Nat) (rows : List (Nat × Task)) : (readOne i rows).1 = rows := by
  unfold readOne
  split <;> rfl

/-- The catalog `postStep` stores when the body decodes. -/
theorem postStep_fst (cat : Catalog) (title : String) (body : ByteArray)
    (h : String.fromUTF8? body = some title) :
    (postStep cat body).1 = postTodos cat title := by
  unfold postStep
  rw [h, postTitle_some]

theorem postStep_none (cat : Catalog) (body : ByteArray)
    (h : String.fromUTF8? body = none) : (postStep cat body).1 = cat := by
  unfold postStep
  rw [h, postTitle_none]

theorem postStep_some (cat : Catalog) (rows : List (Nat × Task)) (title : String)
    (body : ByteArray) (h : readTodos cat = some rows)
    (hutf : String.fromUTF8? body = some title) :
    readTodos (postStep cat body).1 =
      some (Catalog.eval Catalog.empty (addQuery (ofList rows) title)) := by
  rw [postStep_fst cat title body hutf, read_postTodos cat rows title h]
  unfold postedRows
  rfl

/-- The catalog `deleteItem` stores. -/
theorem deleteItem_fst (i : Nat) (cat : Catalog) :
    (deleteItem i cat).1 = deleteTodo cat i := by
  unfold deleteItem
  exact dropTodo_fst cat i

theorem read_postStep (cat : Catalog) (rows : List (Nat × Task)) (title : String)
    (body : ByteArray) (h : readTodos cat = some rows)
    (hutf : String.fromUTF8? body = some title) :
    readTodos (postStep cat body).1 = some (postedRows rows title) := by
  rw [postStep_fst cat title body hutf]
  exact read_postTodos cat rows title h

theorem list_miss_item (i : Nat) :
    matchSegs todoListPath (pathSegs todoItemPath (i, ())) = none :=
  segsMiss todoListPath todoItemPath (i, ())
    (by unfold todoListPath todoItemPath; native_decide)

theorem tag_miss_list (i : Nat) :
    matchSegs todoListPath (pathSegs tagPath (i, ())) = none :=
  segsMiss todoListPath tagPath (i, ())
    (by unfold todoListPath tagPath; native_decide)

theorem tag_miss_item (i : Nat) :
    matchSegs todoItemPath (pathSegs tagPath (i, ())) = none :=
  segsMiss todoItemPath tagPath (i, ())
    (by unfold todoItemPath tagPath; native_decide)

theorem list_miss_api :
    matchSegs todoListPath (pathSegs apiListPath ()) = none :=
  segsMiss todoListPath apiListPath ()
    (by unfold todoListPath apiListPath; native_decide)

theorem item_miss_api_list :
    matchSegs todoItemPath (pathSegs apiListPath ()) = none :=
  segsMiss todoItemPath apiListPath ()
    (by unfold todoItemPath apiListPath todoListPath; native_decide)

theorem tag_miss_api_list :
    matchSegs tagPath (pathSegs apiListPath ()) = none :=
  segsMiss tagPath apiListPath ()
    (by unfold tagPath apiListPath todoListPath; native_decide)

theorem item_miss_api (i : Nat) :
    matchSegs todoItemPath (pathSegs apiItemPath (i, ())) = none :=
  segsMiss todoItemPath apiItemPath (i, ())
    (by unfold todoItemPath apiItemPath; native_decide)

theorem list_miss_user :
    matchSegs todoListPath (pathSegs userPath ()) = none :=
  segsMiss todoListPath userPath ()
    (by unfold todoListPath userPath; native_decide)

theorem tag_miss_user :
    matchSegs tagPath (pathSegs userPath ()) = none :=
  segsMiss tagPath userPath ()
    (by unfold tagPath userPath; native_decide)

theorem api_list_miss_user :
    matchSegs apiListPath (pathSegs userPath ()) = none :=
  segsMiss apiListPath userPath ()
    (by unfold apiListPath userPath todoListPath; native_decide)

theorem api_tag_miss_user :
    matchSegs apiTagPath (pathSegs userPath ()) = none :=
  segsMiss apiTagPath userPath ()
    (by unfold apiTagPath userPath tagPath; native_decide)

theorem list_miss_session :
    matchSegs todoListPath (pathSegs sessionPath ()) = none :=
  segsMiss todoListPath sessionPath ()
    (by unfold todoListPath sessionPath; native_decide)

theorem tag_miss_session :
    matchSegs tagPath (pathSegs sessionPath ()) = none :=
  segsMiss tagPath sessionPath ()
    (by unfold tagPath sessionPath; native_decide)

theorem api_list_miss_session :
    matchSegs apiListPath (pathSegs sessionPath ()) = none :=
  segsMiss apiListPath sessionPath ()
    (by unfold apiListPath sessionPath todoListPath; native_decide)

theorem api_tag_miss_session :
    matchSegs apiTagPath (pathSegs sessionPath ()) = none :=
  segsMiss apiTagPath sessionPath ()
    (by unfold apiTagPath sessionPath tagPath; native_decide)

theorem user_miss_session :
    matchSegs userPath (pathSegs sessionPath ()) = none :=
  segsMiss userPath sessionPath ()
    (by unfold userPath sessionPath; native_decide)

theorem list_miss_private :
    matchSegs todoListPath (pathSegs privateListPath ()) = none :=
  segsMiss todoListPath privateListPath ()
    (by unfold todoListPath privateListPath; native_decide)

theorem tag_miss_private :
    matchSegs tagPath (pathSegs privateListPath ()) = none :=
  segsMiss tagPath privateListPath ()
    (by unfold tagPath privateListPath; native_decide)

theorem api_list_miss_private :
    matchSegs apiListPath (pathSegs privateListPath ()) = none :=
  segsMiss apiListPath privateListPath ()
    (by unfold apiListPath privateListPath todoListPath; native_decide)

theorem api_tag_miss_private :
    matchSegs apiTagPath (pathSegs privateListPath ()) = none :=
  segsMiss apiTagPath privateListPath ()
    (by unfold apiTagPath privateListPath tagPath; native_decide)

theorem user_miss_private :
    matchSegs userPath (pathSegs privateListPath ()) = none :=
  segsMiss userPath privateListPath ()
    (by unfold userPath privateListPath; native_decide)

theorem session_miss_private :
    matchSegs sessionPath (pathSegs privateListPath ()) = none :=
  segsMiss sessionPath privateListPath ()
    (by unfold sessionPath privateListPath; native_decide)

theorem item_miss_private (i : Nat) :
    matchSegs todoItemPath (pathSegs privateItemPath (i, ())) = none :=
  segsMiss todoItemPath privateItemPath (i, ())
    (by unfold todoItemPath privateItemPath; native_decide)

theorem api_item_miss_private (i : Nat) :
    matchSegs apiItemPath (pathSegs privateItemPath (i, ())) = none :=
  segsMiss apiItemPath privateItemPath (i, ())
    (by unfold apiItemPath privateItemPath todoItemPath; native_decide)

theorem list_miss_publish (i : Nat) :
    matchSegs todoListPath (pathSegs publishPath (i, ())) = none :=
  segsMiss todoListPath publishPath (i, ())
    (by unfold todoListPath publishPath; native_decide)

theorem tag_miss_publish (i : Nat) :
    matchSegs tagPath (pathSegs publishPath (i, ())) = none :=
  segsMiss tagPath publishPath (i, ())
    (by unfold tagPath publishPath; native_decide)

theorem api_list_miss_publish (i : Nat) :
    matchSegs apiListPath (pathSegs publishPath (i, ())) = none :=
  segsMiss apiListPath publishPath (i, ())
    (by unfold apiListPath publishPath todoListPath; native_decide)

theorem api_tag_miss_publish (i : Nat) :
    matchSegs apiTagPath (pathSegs publishPath (i, ())) = none :=
  segsMiss apiTagPath publishPath (i, ())
    (by unfold apiTagPath publishPath tagPath; native_decide)

theorem user_miss_publish (i : Nat) :
    matchSegs userPath (pathSegs publishPath (i, ())) = none :=
  segsMiss userPath publishPath (i, ())
    (by unfold userPath publishPath; native_decide)

theorem session_miss_publish (i : Nat) :
    matchSegs sessionPath (pathSegs publishPath (i, ())) = none :=
  segsMiss sessionPath publishPath (i, ())
    (by unfold sessionPath publishPath; native_decide)

theorem private_list_miss_publish (i : Nat) :
    matchSegs privateListPath (pathSegs publishPath (i, ())) = none :=
  segsMiss privateListPath publishPath (i, ())
    (by unfold privateListPath publishPath; native_decide)

theorem list_miss_conceal (i : Nat) :
    matchSegs todoListPath (pathSegs concealPath (i, ())) = none :=
  segsMiss todoListPath concealPath (i, ())
    (by unfold todoListPath concealPath; native_decide)

theorem tag_miss_conceal (i : Nat) :
    matchSegs tagPath (pathSegs concealPath (i, ())) = none :=
  segsMiss tagPath concealPath (i, ())
    (by unfold tagPath concealPath; native_decide)

theorem api_list_miss_conceal (i : Nat) :
    matchSegs apiListPath (pathSegs concealPath (i, ())) = none :=
  segsMiss apiListPath concealPath (i, ())
    (by unfold apiListPath concealPath todoListPath; native_decide)

theorem api_tag_miss_conceal (i : Nat) :
    matchSegs apiTagPath (pathSegs concealPath (i, ())) = none :=
  segsMiss apiTagPath concealPath (i, ())
    (by unfold apiTagPath concealPath tagPath; native_decide)

theorem user_miss_conceal (i : Nat) :
    matchSegs userPath (pathSegs concealPath (i, ())) = none :=
  segsMiss userPath concealPath (i, ())
    (by unfold userPath concealPath; native_decide)

theorem session_miss_conceal (i : Nat) :
    matchSegs sessionPath (pathSegs concealPath (i, ())) = none :=
  segsMiss sessionPath concealPath (i, ())
    (by unfold sessionPath concealPath; native_decide)

theorem private_list_miss_conceal (i : Nat) :
    matchSegs privateListPath (pathSegs concealPath (i, ())) = none :=
  segsMiss privateListPath concealPath (i, ())
    (by unfold privateListPath concealPath; native_decide)

theorem publish_miss_conceal (i : Nat) :
    matchSegs publishPath (pathSegs concealPath (i, ())) = none :=
  segsMiss publishPath concealPath (i, ())
    (by unfold publishPath concealPath; native_decide)

theorem item_miss_conceal (i : Nat) :
    matchSegs todoItemPath (pathSegs concealPath (i, ())) = none :=
  segsMiss todoItemPath concealPath (i, ())
    (by unfold todoItemPath concealPath; native_decide)

theorem api_item_miss_conceal (i : Nat) :
    matchSegs apiItemPath (pathSegs concealPath (i, ())) = none :=
  segsMiss apiItemPath concealPath (i, ())
    (by unfold apiItemPath concealPath todoItemPath; native_decide)

theorem private_item_miss_conceal (i : Nat) :
    matchSegs privateItemPath (pathSegs concealPath (i, ())) = none :=
  segsMiss privateItemPath concealPath (i, ())
    (by unfold privateItemPath concealPath; native_decide)

theorem list_miss_api_item (i : Nat) :
    matchSegs todoListPath (pathSegs apiItemPath (i, ())) = none :=
  segsMiss todoListPath apiItemPath (i, ())
    (by unfold todoListPath apiItemPath; native_decide)

theorem tag_miss_api_item (i : Nat) :
    matchSegs tagPath (pathSegs apiItemPath (i, ())) = none :=
  segsMiss tagPath apiItemPath (i, ())
    (by unfold tagPath apiItemPath todoItemPath; native_decide)

theorem api_list_miss_item (i : Nat) :
    matchSegs apiListPath (pathSegs apiItemPath (i, ())) = none :=
  segsMiss apiListPath apiItemPath (i, ())
    (by unfold apiListPath apiItemPath todoListPath todoItemPath; native_decide)

theorem list_miss_api_tag (i : Nat) :
    matchSegs todoListPath (pathSegs apiTagPath (i, ())) = none :=
  segsMiss todoListPath apiTagPath (i, ())
    (by unfold todoListPath apiTagPath; native_decide)

theorem item_miss_api_tag (i : Nat) :
    matchSegs todoItemPath (pathSegs apiTagPath (i, ())) = none :=
  segsMiss todoItemPath apiTagPath (i, ())
    (by unfold todoItemPath apiTagPath; native_decide)

theorem tag_miss_api_tag (i : Nat) :
    matchSegs tagPath (pathSegs apiTagPath (i, ())) = none :=
  segsMiss tagPath apiTagPath (i, ())
    (by unfold tagPath apiTagPath; native_decide)

theorem api_list_miss_tag (i : Nat) :
    matchSegs apiListPath (pathSegs apiTagPath (i, ())) = none :=
  segsMiss apiListPath apiTagPath (i, ())
    (by unfold apiListPath apiTagPath todoListPath tagPath; native_decide)

theorem api_item_miss_tag (i : Nat) :
    matchSegs apiItemPath (pathSegs apiTagPath (i, ())) = none :=
  segsMiss apiItemPath apiTagPath (i, ())
    (by unfold apiItemPath apiTagPath todoItemPath tagPath; native_decide)

theorem onJson_method {Params : Type} (method : Method) (path : Path Params)
    (params : Params) (doc : Json) :
    (onJson method path params doc).method = method :=
  Web.onJson_method method path params doc

theorem onJson_match {Params : Type} (path : Path Params) (params : Params)
    (method : Method) (doc : Json) :
    matchSegs path (splitAbs (onJson method path params doc).target.path) = some params :=
  Web.onJson_match path params method doc

theorem onJson_miss {ρ σ : Type} (short : Path ρ) (long : Path σ) (params : σ)
    (method : Method) (doc : Json)
    (h : matchSegs short (pathSegs long params) = none) :
    matchSegs short (splitAbs (onJson method long params doc).target.path) = none :=
  Web.onJson_miss short long params method doc h

theorem onJson_read {Params : Type} (method : Method) (path : Path Params)
    (params : Params) (doc : Json) :
    (onJson method path params doc).readJson = some doc :=
  Web.onJson_read method path params doc

theorem titleOf_title (title : String) : titleOf (titleJson title) = some title := by
  unfold titleOf titleJson Json.get
  simp [Json.get.lookup, Json.asString]

theorem credOf_cred (name secret : String) :
    credOf (credJson name secret) = some (name, secret) := by
  unfold credOf credJson Json.get
  simp [Json.get.lookup, Json.asString]

/-- The catalog `jsonListPost` stores when the body is not a title. -/
theorem jsonListPost_none (req : Request) (cat : Catalog)
    (h : req.readJson >>= titleOf = none) :
    (jsonListPost () req cat).1 = cat := by
  unfold jsonListPost
  rw [h, postTitle_none]

/-- The catalog `jsonListPost` stores when the body is a title. -/
theorem jsonListPost_some (req : Request) (cat : Catalog) (title : String)
    (h : req.readJson >>= titleOf = some title) :
    (jsonListPost () req cat).1 = postTodos cat title := by
  unfold jsonListPost
  rw [h, postTitle_some]

theorem jsonItemPut_fst (i : Nat) (req : Request) (cat : Catalog) :
    (jsonItemPut (i, ()) req cat).1 = markTodo cat i := by
  unfold jsonItemPut
  exact putTodo_fst cat i

theorem jsonItemDelete_fst (i : Nat) (req : Request) (cat : Catalog) :
    (jsonItemDelete (i, ()) req cat).1 = deleteTodo cat i := by
  unfold jsonItemDelete
  exact dropTodo_fst cat i

/-- A tag post keeps the todo rows. A missing item or a bad body writes nothing. -/
theorem jsonTagPost_keeps (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) :
    readTodos (jsonTagPost (i, ()) req cat).1 = some rows := by
  unfold jsonTagPost
  exact postName_rows cat rows i (req.readJson >>= nameOf) h

/-- A tag delete keeps the todo rows. -/
theorem jsonTagDelete_keeps (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) :
    readTodos (jsonTagDelete (i, ()) req cat).1 = some rows := by
  unfold jsonTagDelete
  exact dropName_rows cat rows i (req.readJson >>= nameOf) h

theorem tagPost_rows (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) :
    readTodos (tagPost (i, ()) req cat).1 = some rows := by
  unfold tagPost
  exact postName_rows cat rows i (String.fromUTF8? req.body) h

theorem tagDelete_rows (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) :
    readTodos (tagDelete (i, ()) req cat).1 = some rows := by
  unfold tagDelete
  exact dropName_rows cat rows i (String.fromUTF8? req.body) h

theorem jsonSignUp_keeps (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    readTodos (jsonSignUp () req cat).1 = some rows := by
  unfold jsonSignUp
  rw [openAccount_todos]
  exact h

theorem jsonSignIn_keeps (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    readTodos (jsonSignIn () req cat).1 = some rows := by
  unfold jsonSignIn
  rw [openSession_todos]
  exact h

theorem jsonPrivatePost_keeps (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    readTodos (jsonPrivatePost () req cat).1 = some rows := by
  unfold jsonPrivatePost
  rw [postPrivate_todos]
  exact h

theorem jsonPrivatePut_fst (i : Nat) (req : Request) (cat : Catalog) :
    (jsonPrivatePut (i, ()) req cat).1 = (putPrivate cat i).1 := by
  unfold jsonPrivatePut
  rfl

theorem jsonPrivatePut_keeps (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) :
    readTodos (jsonPrivatePut (i, ()) req cat).1 = some rows := by
  unfold jsonPrivatePut
  rw [putPrivate_todos]
  exact h

theorem jsonPrivateDelete_keeps (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) :
    readTodos (jsonPrivateDelete (i, ()) req cat).1 = some rows := by
  unfold jsonPrivateDelete
  rw [dropPrivate_todos]
  exact h

theorem jsonPublish_fst (i : Nat) (req : Request) (cat : Catalog) :
    (jsonPublish (i, ()) req cat).1 = (postPublish cat i).1 := by
  unfold jsonPublish
  rfl

theorem jsonConceal_fst (i : Nat) (req : Request) (cat : Catalog) :
    (jsonConceal (i, ()) req cat).1 = (postConceal cat i).1 := by
  unfold jsonConceal
  rfl

theorem serve_get_list (req : Request) (cat : Catalog)
    (hm : req.method = .get ∨ req.method = .head)
    (hp : matchSegs todoListPath (splitAbs req.target.path) = some ()) :
    serve req cat = listGet () req cat := by
  unfold serve todoResources
  exact resourceOr_hit (Resource.act_get listResource listGet rfl hm) hp

theorem serve_get_item (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .get ∨ req.method = .head)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (hp : matchSegs todoItemPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = itemGet (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_get listResource listGet rfl hm) hl,
      resourceOr_hit (Resource.act_get itemResource itemGet rfl hm) hp]

theorem serve_get_tag (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .get ∨ req.method = .head)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (hp : matchSegs tagPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = tagGet (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_get listResource listGet rfl hm) hl,
      resourceOr_path (Resource.act_get itemResource itemGet rfl hm) hi,
      resourceOr_hit (Resource.act_get tagResource tagGet rfl hm) hp]

theorem serve_get_miss (req : Request) (cat : Catalog)
    (hm : req.method = .get ∨ req.method = .head)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (hal : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hai : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hat : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hpl : matchSegs privateListPath (splitAbs req.target.path) = none) :
    serve req cat = missed req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_get listResource listGet rfl hm) hl,
      resourceOr_path (Resource.act_get itemResource itemGet rfl hm) hi,
      resourceOr_path (Resource.act_get tagResource tagGet rfl hm) ht,
      resourceOr_path (Resource.act_get apiListResource jsonListGet rfl hm) hal,
      resourceOr_path (Resource.act_get apiItemResource jsonItemGet rfl hm) hai,
      resourceOr_path (Resource.act_get apiTagResource jsonTagGet rfl hm) hat,
      resourceOr_verb (Resource.act_get_none userResource rfl hm),
      resourceOr_verb (Resource.act_get_none sessionResource rfl hm),
      resourceOr_path (Resource.act_get privateListResource jsonPrivateGet rfl hm) hpl,
      resourceOr_verb (Resource.act_get_none privateItemResource rfl hm),
      resourceOr_verb (Resource.act_get_none publishResource rfl hm),
      resourceOr_verb (Resource.act_get_none concealResource rfl hm),
      resourceOr_nil]

theorem serve_post_list (req : Request) (cat : Catalog) (hm : req.method = .post)
    (hp : matchSegs todoListPath (splitAbs req.target.path) = some ()) :
    serve req cat = postStep cat req.body := by
  unfold serve todoResources
  rewrite [resourceOr_hit (Resource.act_post listResource listPost rfl hm) hp]
  unfold listPost
  rfl

theorem serve_post_tag (req : Request) (cat : Catalog) (i : Nat) (hm : req.method = .post)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (hp : matchSegs tagPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = tagPost (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_post listResource listPost rfl hm) hl,
      resourceOr_verb (Resource.act_post_none itemResource rfl hm),
      resourceOr_hit (Resource.act_post tagResource tagPost rfl hm) hp]

theorem serve_post_miss (req : Request) (cat : Catalog) (hm : req.method = .post)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hg : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hu : matchSegs userPath (splitAbs req.target.path) = none)
    (hs : matchSegs sessionPath (splitAbs req.target.path) = none)
    (hpv : matchSegs privateListPath (splitAbs req.target.path) = none)
    (hpub : matchSegs publishPath (splitAbs req.target.path) = none) :
    serve req cat = missed req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_post listResource listPost rfl hm) hl,
      resourceOr_verb (Resource.act_post_none itemResource rfl hm),
      resourceOr_path (Resource.act_post tagResource tagPost rfl hm) ht,
      resourceOr_path (Resource.act_post apiListResource jsonListPost rfl hm) ha,
      resourceOr_verb (Resource.act_post_none apiItemResource rfl hm),
      resourceOr_path (Resource.act_post apiTagResource jsonTagPost rfl hm) hg,
      resourceOr_path (Resource.act_post userResource jsonSignUp rfl hm) hu,
      resourceOr_path (Resource.act_post sessionResource jsonSignIn rfl hm) hs,
      resourceOr_path (Resource.act_post privateListResource jsonPrivatePost rfl hm) hpv,
      resourceOr_verb (Resource.act_post_none privateItemResource rfl hm),
      resourceOr_path (Resource.act_post publishResource jsonPublish rfl hm) hpub,
      resourceOr_verb (Resource.act_post_none concealResource rfl hm),
      resourceOr_nil]

theorem serve_put_item (req : Request) (cat : Catalog) (i : Nat) (hm : req.method = .put)
    (hp : matchSegs todoItemPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = markDone i cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_put_none listResource rfl hm)]
  rewrite [resourceOr_hit (Resource.act_put itemResource itemPut rfl hm) hp]
  unfold itemPut
  rfl

theorem serve_put_miss (req : Request) (cat : Catalog) (hm : req.method = .put)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hpi : matchSegs privateItemPath (splitAbs req.target.path) = none)
    (hcon : matchSegs concealPath (splitAbs req.target.path) = none) :
    serve req cat = missed req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_put_none listResource rfl hm),
      resourceOr_path (Resource.act_put itemResource itemPut rfl hm) hi,
      resourceOr_verb (Resource.act_put_none tagResource rfl hm),
      resourceOr_verb (Resource.act_put_none apiListResource rfl hm),
      resourceOr_path (Resource.act_put apiItemResource jsonItemPut rfl hm) ha,
      resourceOr_verb (Resource.act_put_none apiTagResource rfl hm),
      resourceOr_verb (Resource.act_put_none userResource rfl hm),
      resourceOr_verb (Resource.act_put_none sessionResource rfl hm),
      resourceOr_verb (Resource.act_put_none privateListResource rfl hm),
      resourceOr_path (Resource.act_put privateItemResource jsonPrivatePut rfl hm) hpi,
      resourceOr_verb (Resource.act_put_none publishResource rfl hm),
      resourceOr_path (Resource.act_put concealResource jsonConceal rfl hm) hcon,
      resourceOr_nil]

theorem serve_delete_item (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .delete)
    (hp : matchSegs todoItemPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = itemDelete (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_delete_none listResource rfl hm),
      resourceOr_hit (Resource.act_delete itemResource itemDelete rfl hm) hp]

theorem serve_delete_tag (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .delete)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (hp : matchSegs tagPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = tagDelete (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_delete_none listResource rfl hm),
      resourceOr_path (Resource.act_delete itemResource itemDelete rfl hm) hi,
      resourceOr_hit (Resource.act_delete tagResource tagDelete rfl hm) hp]

theorem serve_delete_miss (req : Request) (cat : Catalog) (hm : req.method = .delete)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hg : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hpi : matchSegs privateItemPath (splitAbs req.target.path) = none) :
    serve req cat = missed req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_delete_none listResource rfl hm),
      resourceOr_path (Resource.act_delete itemResource itemDelete rfl hm) hi,
      resourceOr_path (Resource.act_delete tagResource tagDelete rfl hm) ht,
      resourceOr_verb (Resource.act_delete_none apiListResource rfl hm),
      resourceOr_path (Resource.act_delete apiItemResource jsonItemDelete rfl hm) ha,
      resourceOr_path (Resource.act_delete apiTagResource jsonTagDelete rfl hm) hg,
      resourceOr_verb (Resource.act_delete_none userResource rfl hm),
      resourceOr_verb (Resource.act_delete_none sessionResource rfl hm),
      resourceOr_verb (Resource.act_delete_none privateListResource rfl hm),
      resourceOr_path (Resource.act_delete privateItemResource jsonPrivateDelete rfl hm) hpi,
      resourceOr_verb (Resource.act_delete_none publishResource rfl hm),
      resourceOr_verb (Resource.act_delete_none concealResource rfl hm),
      resourceOr_nil]

theorem serve_get_api (req : Request) (cat : Catalog)
    (hm : req.method = .get ∨ req.method = .head)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (hp : matchSegs apiListPath (splitAbs req.target.path) = some ()) :
    serve req cat = jsonListGet () req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_get listResource listGet rfl hm) hl,
      resourceOr_path (Resource.act_get itemResource itemGet rfl hm) hi,
      resourceOr_path (Resource.act_get tagResource tagGet rfl hm) ht,
      resourceOr_hit (Resource.act_get apiListResource jsonListGet rfl hm) hp]

theorem serve_get_api_item (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .get ∨ req.method = .head)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (hal : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hp : matchSegs apiItemPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonItemGet (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_get listResource listGet rfl hm) hl,
      resourceOr_path (Resource.act_get itemResource itemGet rfl hm) hi,
      resourceOr_path (Resource.act_get tagResource tagGet rfl hm) ht,
      resourceOr_path (Resource.act_get apiListResource jsonListGet rfl hm) hal,
      resourceOr_hit (Resource.act_get apiItemResource jsonItemGet rfl hm) hp]

theorem serve_get_api_tag (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .get ∨ req.method = .head)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (hal : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hai : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hp : matchSegs apiTagPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonTagGet (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_get listResource listGet rfl hm) hl,
      resourceOr_path (Resource.act_get itemResource itemGet rfl hm) hi,
      resourceOr_path (Resource.act_get tagResource tagGet rfl hm) ht,
      resourceOr_path (Resource.act_get apiListResource jsonListGet rfl hm) hal,
      resourceOr_path (Resource.act_get apiItemResource jsonItemGet rfl hm) hai,
      resourceOr_hit (Resource.act_get apiTagResource jsonTagGet rfl hm) hp]

theorem serve_post_api (req : Request) (cat : Catalog) (hm : req.method = .post)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (hp : matchSegs apiListPath (splitAbs req.target.path) = some ()) :
    serve req cat = jsonListPost () req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_post listResource listPost rfl hm) hl,
      resourceOr_verb (Resource.act_post_none itemResource rfl hm),
      resourceOr_path (Resource.act_post tagResource tagPost rfl hm) ht,
      resourceOr_hit (Resource.act_post apiListResource jsonListPost rfl hm) hp]

theorem serve_post_api_tag (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .post)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hp : matchSegs apiTagPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonTagPost (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_post listResource listPost rfl hm) hl,
      resourceOr_verb (Resource.act_post_none itemResource rfl hm),
      resourceOr_path (Resource.act_post tagResource tagPost rfl hm) ht,
      resourceOr_path (Resource.act_post apiListResource jsonListPost rfl hm) ha,
      resourceOr_verb (Resource.act_post_none apiItemResource rfl hm),
      resourceOr_hit (Resource.act_post apiTagResource jsonTagPost rfl hm) hp]

theorem serve_post_user (req : Request) (cat : Catalog) (hm : req.method = .post)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hg : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hp : matchSegs userPath (splitAbs req.target.path) = some ()) :
    serve req cat = jsonSignUp () req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_post listResource listPost rfl hm) hl,
      resourceOr_verb (Resource.act_post_none itemResource rfl hm),
      resourceOr_path (Resource.act_post tagResource tagPost rfl hm) ht,
      resourceOr_path (Resource.act_post apiListResource jsonListPost rfl hm) ha,
      resourceOr_verb (Resource.act_post_none apiItemResource rfl hm),
      resourceOr_path (Resource.act_post apiTagResource jsonTagPost rfl hm) hg,
      resourceOr_hit (Resource.act_post userResource jsonSignUp rfl hm) hp]

theorem serve_post_session (req : Request) (cat : Catalog) (hm : req.method = .post)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hg : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hu : matchSegs userPath (splitAbs req.target.path) = none)
    (hp : matchSegs sessionPath (splitAbs req.target.path) = some ()) :
    serve req cat = jsonSignIn () req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_post listResource listPost rfl hm) hl,
      resourceOr_verb (Resource.act_post_none itemResource rfl hm),
      resourceOr_path (Resource.act_post tagResource tagPost rfl hm) ht,
      resourceOr_path (Resource.act_post apiListResource jsonListPost rfl hm) ha,
      resourceOr_verb (Resource.act_post_none apiItemResource rfl hm),
      resourceOr_path (Resource.act_post apiTagResource jsonTagPost rfl hm) hg,
      resourceOr_path (Resource.act_post userResource jsonSignUp rfl hm) hu,
      resourceOr_hit (Resource.act_post sessionResource jsonSignIn rfl hm) hp]

theorem serve_put_api (req : Request) (cat : Catalog) (i : Nat) (hm : req.method = .put)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (hp : matchSegs apiItemPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonItemPut (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_put_none listResource rfl hm),
      resourceOr_path (Resource.act_put itemResource itemPut rfl hm) hi,
      resourceOr_verb (Resource.act_put_none tagResource rfl hm),
      resourceOr_verb (Resource.act_put_none apiListResource rfl hm),
      resourceOr_hit (Resource.act_put apiItemResource jsonItemPut rfl hm) hp]

theorem serve_delete_api (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .delete)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (hp : matchSegs apiItemPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonItemDelete (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_delete_none listResource rfl hm),
      resourceOr_path (Resource.act_delete itemResource itemDelete rfl hm) hi,
      resourceOr_path (Resource.act_delete tagResource tagDelete rfl hm) ht,
      resourceOr_verb (Resource.act_delete_none apiListResource rfl hm),
      resourceOr_hit (Resource.act_delete apiItemResource jsonItemDelete rfl hm) hp]

theorem serve_delete_api_tag (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .delete)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hp : matchSegs apiTagPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonTagDelete (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_delete_none listResource rfl hm),
      resourceOr_path (Resource.act_delete itemResource itemDelete rfl hm) hi,
      resourceOr_path (Resource.act_delete tagResource tagDelete rfl hm) ht,
      resourceOr_verb (Resource.act_delete_none apiListResource rfl hm),
      resourceOr_path (Resource.act_delete apiItemResource jsonItemDelete rfl hm) ha,
      resourceOr_hit (Resource.act_delete apiTagResource jsonTagDelete rfl hm) hp]

theorem serve_get_list_on (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    serve (onPath .get todoListPath () ByteArray.empty) cat =
      (cat, htmlResponse Status.ok [] (viewPage rows (readTags cat))) := by
  rw [serve_get_list (onPath .get todoListPath () ByteArray.empty) cat
      (Or.inl (onPath_method .get todoListPath () ByteArray.empty))
      (onPath_match todoListPath () .get ByteArray.empty)]
  unfold listGet storedTodos
  simp [h]

theorem serve_get_item_on (i : Nat) (cat : Catalog) :
    serve (onPath .get todoItemPath (i, ()) ByteArray.empty) cat =
      itemGet (i, ()) (onPath .get todoItemPath (i, ()) ByteArray.empty) cat :=
  serve_get_item (onPath .get todoItemPath (i, ()) ByteArray.empty) cat i
    (Or.inl (onPath_method .get todoItemPath (i, ()) ByteArray.empty))
    (onPath_miss todoListPath todoItemPath (i, ()) .get ByteArray.empty (list_miss_item i))
    (onPath_match todoItemPath (i, ()) .get ByteArray.empty)

theorem serve_post_list_on (body : ByteArray) (cat : Catalog) :
    serve (onPath .post todoListPath () body) cat = postStep cat body := by
  have hs := serve_post_list (onPath .post todoListPath () body) cat
    (onPath_method .post todoListPath () body)
    (onPath_match todoListPath () .post body)
  rw [onPath_body .post todoListPath () body] at hs
  exact hs

theorem serve_put_item_on (i : Nat) (cat : Catalog) :
    serve (onPath .put todoItemPath (i, ()) ByteArray.empty) cat = markDone i cat :=
  serve_put_item (onPath .put todoItemPath (i, ()) ByteArray.empty) cat i
    (onPath_method .put todoItemPath (i, ()) ByteArray.empty)
    (onPath_match todoItemPath (i, ()) .put ByteArray.empty)

theorem serve_delete_item_on (i : Nat) (cat : Catalog) :
    serve (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat =
      itemDelete (i, ()) (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat :=
  serve_delete_item (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat i
    (onPath_method .delete todoItemPath (i, ()) ByteArray.empty)
    (onPath_match todoItemPath (i, ()) .delete ByteArray.empty)

theorem serve_post_tag_on (i : Nat) (body : ByteArray) (cat : Catalog) :
    serve (onPath .post tagPath (i, ()) body) cat =
      tagPost (i, ()) (onPath .post tagPath (i, ()) body) cat :=
  serve_post_tag (onPath .post tagPath (i, ()) body) cat i
    (onPath_method .post tagPath (i, ()) body)
    (onPath_miss todoListPath tagPath (i, ()) .post body (tag_miss_list i))
    (onPath_match tagPath (i, ()) .post body)

theorem serve_delete_tag_on (i : Nat) (body : ByteArray) (cat : Catalog) :
    serve (onPath .delete tagPath (i, ()) body) cat =
      tagDelete (i, ()) (onPath .delete tagPath (i, ()) body) cat :=
  serve_delete_tag (onPath .delete tagPath (i, ()) body) cat i
    (onPath_method .delete tagPath (i, ()) body)
    (onPath_miss todoItemPath tagPath (i, ()) .delete body (tag_miss_item i))
    (onPath_match tagPath (i, ()) .delete body)

theorem serve_get_private (req : Request) (cat : Catalog)
    (hm : req.method = .get ∨ req.method = .head)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (hal : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hai : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hat : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hp : matchSegs privateListPath (splitAbs req.target.path) = some ()) :
    serve req cat = jsonPrivateGet () req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_get listResource listGet rfl hm) hl,
      resourceOr_path (Resource.act_get itemResource itemGet rfl hm) hi,
      resourceOr_path (Resource.act_get tagResource tagGet rfl hm) ht,
      resourceOr_path (Resource.act_get apiListResource jsonListGet rfl hm) hal,
      resourceOr_path (Resource.act_get apiItemResource jsonItemGet rfl hm) hai,
      resourceOr_path (Resource.act_get apiTagResource jsonTagGet rfl hm) hat,
      resourceOr_verb (Resource.act_get_none userResource rfl hm),
      resourceOr_verb (Resource.act_get_none sessionResource rfl hm),
      resourceOr_hit (Resource.act_get privateListResource jsonPrivateGet rfl hm) hp]

theorem serve_post_private (req : Request) (cat : Catalog) (hm : req.method = .post)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hg : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hu : matchSegs userPath (splitAbs req.target.path) = none)
    (hs : matchSegs sessionPath (splitAbs req.target.path) = none)
    (hp : matchSegs privateListPath (splitAbs req.target.path) = some ()) :
    serve req cat = jsonPrivatePost () req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_post listResource listPost rfl hm) hl,
      resourceOr_verb (Resource.act_post_none itemResource rfl hm),
      resourceOr_path (Resource.act_post tagResource tagPost rfl hm) ht,
      resourceOr_path (Resource.act_post apiListResource jsonListPost rfl hm) ha,
      resourceOr_verb (Resource.act_post_none apiItemResource rfl hm),
      resourceOr_path (Resource.act_post apiTagResource jsonTagPost rfl hm) hg,
      resourceOr_path (Resource.act_post userResource jsonSignUp rfl hm) hu,
      resourceOr_path (Resource.act_post sessionResource jsonSignIn rfl hm) hs,
      resourceOr_hit (Resource.act_post privateListResource jsonPrivatePost rfl hm) hp]

theorem serve_post_publish (req : Request) (cat : Catalog) (i : Nat) (hm : req.method = .post)
    (hl : matchSegs todoListPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiListPath (splitAbs req.target.path) = none)
    (hg : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hu : matchSegs userPath (splitAbs req.target.path) = none)
    (hs : matchSegs sessionPath (splitAbs req.target.path) = none)
    (hpv : matchSegs privateListPath (splitAbs req.target.path) = none)
    (hp : matchSegs publishPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonPublish (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_path (Resource.act_post listResource listPost rfl hm) hl,
      resourceOr_verb (Resource.act_post_none itemResource rfl hm),
      resourceOr_path (Resource.act_post tagResource tagPost rfl hm) ht,
      resourceOr_path (Resource.act_post apiListResource jsonListPost rfl hm) ha,
      resourceOr_verb (Resource.act_post_none apiItemResource rfl hm),
      resourceOr_path (Resource.act_post apiTagResource jsonTagPost rfl hm) hg,
      resourceOr_path (Resource.act_post userResource jsonSignUp rfl hm) hu,
      resourceOr_path (Resource.act_post sessionResource jsonSignIn rfl hm) hs,
      resourceOr_path (Resource.act_post privateListResource jsonPrivatePost rfl hm) hpv,
      resourceOr_verb (Resource.act_post_none privateItemResource rfl hm),
      resourceOr_hit (Resource.act_post publishResource jsonPublish rfl hm) hp]

theorem serve_put_conceal (req : Request) (cat : Catalog) (i : Nat) (hm : req.method = .put)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hpi : matchSegs privateItemPath (splitAbs req.target.path) = none)
    (hp : matchSegs concealPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonConceal (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_put_none listResource rfl hm),
      resourceOr_path (Resource.act_put itemResource itemPut rfl hm) hi,
      resourceOr_verb (Resource.act_put_none tagResource rfl hm),
      resourceOr_verb (Resource.act_put_none apiListResource rfl hm),
      resourceOr_path (Resource.act_put apiItemResource jsonItemPut rfl hm) ha,
      resourceOr_verb (Resource.act_put_none apiTagResource rfl hm),
      resourceOr_verb (Resource.act_put_none userResource rfl hm),
      resourceOr_verb (Resource.act_put_none sessionResource rfl hm),
      resourceOr_verb (Resource.act_put_none privateListResource rfl hm),
      resourceOr_path (Resource.act_put privateItemResource jsonPrivatePut rfl hm) hpi,
      resourceOr_verb (Resource.act_put_none publishResource rfl hm),
      resourceOr_hit (Resource.act_put concealResource jsonConceal rfl hm) hp]

theorem serve_put_private (req : Request) (cat : Catalog) (i : Nat) (hm : req.method = .put)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hp : matchSegs privateItemPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonPrivatePut (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_put_none listResource rfl hm),
      resourceOr_path (Resource.act_put itemResource itemPut rfl hm) hi,
      resourceOr_verb (Resource.act_put_none tagResource rfl hm),
      resourceOr_verb (Resource.act_put_none apiListResource rfl hm),
      resourceOr_path (Resource.act_put apiItemResource jsonItemPut rfl hm) ha,
      resourceOr_verb (Resource.act_put_none apiTagResource rfl hm),
      resourceOr_verb (Resource.act_put_none userResource rfl hm),
      resourceOr_verb (Resource.act_put_none sessionResource rfl hm),
      resourceOr_verb (Resource.act_put_none privateListResource rfl hm),
      resourceOr_hit (Resource.act_put privateItemResource jsonPrivatePut rfl hm) hp]

theorem serve_delete_private (req : Request) (cat : Catalog) (i : Nat)
    (hm : req.method = .delete)
    (hi : matchSegs todoItemPath (splitAbs req.target.path) = none)
    (ht : matchSegs tagPath (splitAbs req.target.path) = none)
    (ha : matchSegs apiItemPath (splitAbs req.target.path) = none)
    (hg : matchSegs apiTagPath (splitAbs req.target.path) = none)
    (hp : matchSegs privateItemPath (splitAbs req.target.path) = some (i, ())) :
    serve req cat = jsonPrivateDelete (i, ()) req cat := by
  unfold serve todoResources
  rw [resourceOr_verb (Resource.act_delete_none listResource rfl hm),
      resourceOr_path (Resource.act_delete itemResource itemDelete rfl hm) hi,
      resourceOr_path (Resource.act_delete tagResource tagDelete rfl hm) ht,
      resourceOr_verb (Resource.act_delete_none apiListResource rfl hm),
      resourceOr_path (Resource.act_delete apiItemResource jsonItemDelete rfl hm) ha,
      resourceOr_path (Resource.act_delete apiTagResource jsonTagDelete rfl hm) hg,
      resourceOr_verb (Resource.act_delete_none userResource rfl hm),
      resourceOr_verb (Resource.act_delete_none sessionResource rfl hm),
      resourceOr_verb (Resource.act_delete_none privateListResource rfl hm),
      resourceOr_hit (Resource.act_delete privateItemResource jsonPrivateDelete rfl hm) hp]

theorem serve_get_rows (req : Request) (cat : Catalog)
    (hm : req.method = .get ∨ req.method = .head) :
    (serve req cat).1 = cat := by
  cases hl : matchSegs todoListPath (splitAbs req.target.path) with
  | some u =>
    cases u
    rw [serve_get_list req cat hm hl]
    unfold listGet
    rfl
  | none =>
    cases hi : matchSegs todoItemPath (splitAbs req.target.path) with
    | some p =>
      cases p with
      | mk i u =>
        cases u
        rw [serve_get_item req cat i hm hl hi]
        unfold itemGet
        split <;> rfl
    | none =>
      cases ht : matchSegs tagPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk i u =>
          cases u
          rw [serve_get_tag req cat i hm hl hi ht]
          unfold tagGet
          rfl
      | none =>
        cases hal : matchSegs apiListPath (splitAbs req.target.path) with
        | some u =>
          cases u
          rw [serve_get_api req cat hm hl hi ht hal]
          unfold jsonListGet
          rfl
        | none =>
          cases hai : matchSegs apiItemPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk i u =>
              cases u
              rw [serve_get_api_item req cat i hm hl hi ht hal hai]
              unfold jsonItemGet
              split <;> rfl
          | none =>
            cases hat : matchSegs apiTagPath (splitAbs req.target.path) with
            | some p =>
              cases p with
              | mk i u =>
                cases u
                rw [serve_get_api_tag req cat i hm hl hi ht hal hai hat]
                unfold jsonTagGet
                split <;> rfl
            | none =>
              cases hpl : matchSegs privateListPath (splitAbs req.target.path) with
              | some u =>
                cases u
                rw [serve_get_private req cat hm hl hi ht hal hai hat hpl]
                unfold jsonPrivateGet
                split <;> rfl
              | none =>
                rw [serve_get_miss req cat hm hl hi ht hal hai hat hpl]
                unfold missed
                rfl

/-- One request is the resource match. The handler writes the catalog. -/
theorem step_run (req : Request) (cat : Catalog) : todo.step req cat = serve req cat := by
  simp only [todo]

theorem step_rows (req : Request) (cat : Catalog) (rows newRows : List (Nat × Task))
    (resp : Response) (_h : readTodos cat = some rows)
    (hs : serve req cat = (saved cat rows newRows, resp)) :
    todo.step req cat = (saved cat rows newRows, resp) := by
  rw [step_run req cat, hs]

/-- A request keeps the catalog when the handler writes nothing. -/
theorem step_same (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (_h : readTodos cat = some rows) (hact : (serve req cat).1 = cat) :
    (todo.step req cat).1 = cat := by
  rw [step_run req cat, hact]

theorem step_reply (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (step : Catalog × Response) (_h : readTodos cat = some rows)
    (hs : serve req cat = step) : todo.step req cat = step := by
  rw [step_run req cat, hs]

theorem step_static (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (resp : Response) (h : readTodos cat = some rows)
    (hs : serve req cat = (cat, resp)) : todo.step req cat = (cat, resp) := by
  rw [step_reply req cat rows (cat, resp) h hs]

theorem step_kept (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hs : (serve req cat).1 = cat) :
    (todo.step req cat).1 = cat :=
  step_same req cat rows h hs

theorem step_tags (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (newTags : List (Nat × String)) (resp : Response) (h : readTodos cat = some rows)
    (hs : serve req cat = (savedTags cat (readTags cat) newTags, resp))
    (hnd : newTags.Nodup) :
    readTodos (todo.step req cat).1 = some rows ∧
      readTags (todo.step req cat).1 = newTags ∧
      (todo.step req cat).2 = resp := by
  have hstep := step_reply req cat rows (savedTags cat (readTags cat) newTags, resp) h hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep, readTodos_savedTags]
    exact h
  · rw [hstep]
    exact readTags_savedTags_eq cat (readTags cat) newTags rfl hnd
  · rw [hstep]

theorem step_secondary (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (newTags : List (Nat × String)) (_h : readTodos cat = some rows)
    (hs : readTags (serve req cat).1 = newTags)
    (hp : readTodos (serve req cat).1 = some rows) :
    readTodos (todo.step req cat).1 = some rows ∧
      readTags (todo.step req cat).1 = newTags := by
  rw [step_run req cat]
  exact ⟨hp, hs⟩

theorem step_both (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (newTags : List (Nat × String)) (_h : readTodos cat = some rows)
    (ht : readTags (serve req cat).1 = newTags) :
    readTags (todo.step req cat).1 = newTags := by
  rw [step_run req cat, ht]

theorem step_replaced (req : Request) (cat : Catalog) (rows newRows : List (Nat × Task))
    (resp : Response) (_h : readTodos cat = some rows)
    (hchg : newRows ≠ rows) (hs : serve req cat = (saved cat rows newRows, resp)) :
    (todo.step req cat).1 =
      Catalog.write cat rowCodec todosName (ofList newRows) := by
  rw [step_run req cat, hs]
  unfold saved
  have hfalse : (newRows == rows) = false := (beq_eq_false_iff_ne).mpr hchg
  have hnot : ¬ ((newRows == rows) = true) := by
    rw [hfalse]
    exact Bool.false_ne_true
  exact Catalog.writeIf_replace cat rowCodec todosName rows newRows hnot

theorem step_read (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (_h : readTodos cat = some rows) :
    readTodos (todo.step req cat).1 = readTodos (serve req cat).1 := by
  rw [step_run req cat]

/-- The stored todo rows, by verb and path. Each leaf is the handler that ran. -/
theorem serve_by_verb {P : List (Nat × Task) → Prop} (req : Request) (cat : Catalog)
    (rows : List (Nat × Task)) (h : readTodos cat = some rows)
    (hget : req.method = .get → P rows) (hhead : req.method = .head → P rows)
    (hpost : req.method = .post →
      matchSegs todoListPath (splitAbs req.target.path) = some () →
      P (match String.fromUTF8? req.body with
        | none => rows
        | some title => postedRows rows title))
    (hpostApi : req.method = .post →
      matchSegs apiListPath (splitAbs req.target.path) = some () →
      P (match req.readJson >>= titleOf with
        | none => rows
        | some title => postedRows rows title))
    (hpostMiss : req.method = .post →
      matchSegs todoListPath (splitAbs req.target.path) = none → P rows)
    (hput : ∀ i, req.method = .put →
      matchSegs todoItemPath (splitAbs req.target.path) = some (i, ()) →
      P (markedRows i rows))
    (hputApi : ∀ i, req.method = .put →
      matchSegs apiItemPath (splitAbs req.target.path) = some (i, ()) →
      P (markedRows i rows))
    (hputMiss : req.method = .put →
      matchSegs todoItemPath (splitAbs req.target.path) = none → P rows)
    (hdelete : ∀ i, req.method = .delete →
      matchSegs todoItemPath (splitAbs req.target.path) = some (i, ()) →
      P (deletedRows i rows))
    (hdeleteApi : ∀ i, req.method = .delete →
      matchSegs apiItemPath (splitAbs req.target.path) = some (i, ()) →
      P (deletedRows i rows))
    (hdeleteMiss : req.method = .delete →
      matchSegs todoItemPath (splitAbs req.target.path) = none → P rows)
    (hpublish : ∀ i, req.method = .post →
      matchSegs publishPath (splitAbs req.target.path) = some (i, ()) →
      P (match signed cat with
        | none => rows
        | some name => publishedRows rows (readPrivate cat) name i))
    (hconceal : ∀ i, req.method = .put →
      matchSegs concealPath (splitAbs req.target.path) = some (i, ()) →
      P (match signed cat with
        | none => rows
        | some _ => deletedRows i rows)) :
    ∃ rows', readTodos (serve req cat).1 = some rows' ∧ P rows' := by
  cases hm : req.method with
  | get =>
    refine ⟨rows, ?_, hget hm⟩
    rw [serve_get_rows req cat (Or.inl hm), h]
  | head =>
    refine ⟨rows, ?_, hhead hm⟩
    rw [serve_get_rows req cat (Or.inr hm), h]
  | post =>
    cases hp : matchSegs todoListPath (splitAbs req.target.path) with
    | some u =>
      cases u
      rw [serve_post_list req cat hm hp]
      cases hutf : String.fromUTF8? req.body with
      | none =>
        have hcat : (postStep cat req.body).1 = cat := postStep_none cat req.body hutf
        refine ⟨rows, ?_, ?_⟩
        · rw [hcat, h]
        · simpa [hutf] using hpost hm hp
      | some title =>
        refine ⟨postedRows rows title, read_postStep cat rows title req.body h hutf, ?_⟩
        simpa [hutf] using hpost hm hp
    | none =>
      cases ht : matchSegs tagPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk i u =>
          cases u
          rw [serve_post_tag req cat i hm hp ht]
          exact ⟨rows, tagPost_rows req cat rows i h, hpostMiss hm hp⟩
      | none =>
        cases ha : matchSegs apiListPath (splitAbs req.target.path) with
        | some u =>
          cases u
          rw [serve_post_api req cat hm hp ht ha]
          cases hdec : req.readJson >>= titleOf with
          | none =>
            have hcat : (jsonListPost () req cat).1 = cat :=
              jsonListPost_none req cat hdec
            refine ⟨rows, ?_, ?_⟩
            · rw [hcat, h]
            · simpa [hdec] using hpostApi hm ha
          | some title =>
            refine ⟨postedRows rows title, ?_, ?_⟩
            · rw [jsonListPost_some req cat title hdec]
              exact read_postTodos cat rows title h
            · simpa [hdec] using hpostApi hm ha
        | none =>
          cases hg : matchSegs apiTagPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk i u =>
              cases u
              rw [serve_post_api_tag req cat i hm hp ht ha hg]
              exact ⟨rows, jsonTagPost_keeps req cat rows i h, hpostMiss hm hp⟩
          | none =>
            cases hu : matchSegs userPath (splitAbs req.target.path) with
            | some u =>
              cases u
              rw [serve_post_user req cat hm hp ht ha hg hu]
              exact ⟨rows, jsonSignUp_keeps req cat rows h, hpostMiss hm hp⟩
            | none =>
              cases hs : matchSegs sessionPath (splitAbs req.target.path) with
              | some u =>
                cases u
                rw [serve_post_session req cat hm hp ht ha hg hu hs]
                exact ⟨rows, jsonSignIn_keeps req cat rows h, hpostMiss hm hp⟩
              | none =>
                cases hpv : matchSegs privateListPath (splitAbs req.target.path) with
                | some u =>
                  cases u
                  rw [serve_post_private req cat hm hp ht ha hg hu hs hpv]
                  exact ⟨rows, jsonPrivatePost_keeps req cat rows h, hpostMiss hm hp⟩
                | none =>
                  cases hpub : matchSegs publishPath (splitAbs req.target.path) with
                  | some p =>
                    cases p with
                    | mk i u =>
                      cases u
                      rw [serve_post_publish req cat i hm hp ht ha hg hu hs hpv hpub,
                        jsonPublish_fst]
                      cases hsign : signed cat with
                      | none =>
                        have hcat : (postPublish cat i).1 = cat := by
                          rw [postPublish_unsigned cat i hsign]
                        refine ⟨rows, ?_, ?_⟩
                        · rw [hcat, h]
                        · simpa [hsign] using hpublish i hm hpub
                      | some name =>
                        refine ⟨publishedRows rows (readPrivate cat) name i, ?_, ?_⟩
                        · have hstep : (postPublish cat i).1 = publishPrivate cat name i :=
                            postPublish_fst cat name i hsign
                          rw [hstep]
                          exact readTodos_publishPrivate cat rows name i h
                        · simpa [hsign] using hpublish i hm hpub
                  | none =>
                    rw [serve_post_miss req cat hm hp ht ha hg hu hs hpv hpub]
                    unfold missed
                    exact ⟨rows, h, hpostMiss hm hp⟩
  | put =>
    cases hp : matchSegs todoItemPath (splitAbs req.target.path) with
    | some p =>
      cases p with
      | mk i u =>
        cases u
        rw [serve_put_item req cat i hm hp, markDone_fst]
        exact ⟨markedRows i rows, read_markTodo cat rows i h, hput i hm hp⟩
    | none =>
      cases ha : matchSegs apiItemPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk i u =>
          cases u
          rw [serve_put_api req cat i hm hp ha, jsonItemPut_fst]
          exact ⟨markedRows i rows, read_markTodo cat rows i h, hputApi i hm ha⟩
      | none =>
        cases hpi : matchSegs privateItemPath (splitAbs req.target.path) with
        | some p =>
          cases p with
          | mk i u =>
            cases u
            rw [serve_put_private req cat i hm hp ha hpi, jsonPrivatePut_fst]
            exact ⟨rows, by rw [putPrivate_todos]; exact h, hputMiss hm hp⟩
        | none =>
          cases hcon : matchSegs concealPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk i u =>
              cases u
              rw [serve_put_conceal req cat i hm hp ha hpi hcon, jsonConceal_fst]
              cases hsign : signed cat with
              | none =>
                have hcat : (postConceal cat i).1 = cat := by
                  rw [postConceal_unsigned cat i hsign]
                refine ⟨rows, ?_, ?_⟩
                · rw [hcat, h]
                · simpa [hsign] using hconceal i hm hcon
              | some name =>
                refine ⟨deletedRows i rows, ?_, ?_⟩
                · have hstep : (postConceal cat i).1 = concealPublic cat name i :=
                    postConceal_fst cat name i hsign
                  rw [hstep]
                  exact readTodos_concealPublic cat rows name i h
                · simpa [hsign] using hconceal i hm hcon
          | none =>
            rw [serve_put_miss req cat hm hp ha hpi hcon]
            unfold missed
            exact ⟨rows, h, hputMiss hm hp⟩
  | delete =>
    cases hp : matchSegs todoItemPath (splitAbs req.target.path) with
    | some p =>
      cases p with
      | mk i u =>
        cases u
        rw [serve_delete_item req cat i hm hp]
        unfold itemDelete
        rw [deleteItem_fst]
        exact ⟨deletedRows i rows, read_deleteTodo cat rows i h, hdelete i hm hp⟩
    | none =>
      cases ht : matchSegs tagPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk i u =>
          cases u
          rw [serve_delete_tag req cat i hm hp ht]
          exact ⟨rows, tagDelete_rows req cat rows i h, hdeleteMiss hm hp⟩
      | none =>
        cases ha : matchSegs apiItemPath (splitAbs req.target.path) with
        | some p =>
          cases p with
          | mk i u =>
            cases u
            rw [serve_delete_api req cat i hm hp ht ha, jsonItemDelete_fst]
            exact ⟨deletedRows i rows, read_deleteTodo cat rows i h, hdeleteApi i hm ha⟩
        | none =>
          cases hg : matchSegs apiTagPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk i u =>
              cases u
              rw [serve_delete_api_tag req cat i hm hp ht ha hg]
              exact ⟨rows, jsonTagDelete_keeps req cat rows i h, hdeleteMiss hm hp⟩
          | none =>
            cases hpi : matchSegs privateItemPath (splitAbs req.target.path) with
            | some p =>
              cases p with
              | mk i u =>
                cases u
                rw [serve_delete_private req cat i hm hp ht ha hg hpi]
                exact ⟨rows, jsonPrivateDelete_keeps req cat rows i h, hdeleteMiss hm hp⟩
            | none =>
              rw [serve_delete_miss req cat hm hp ht ha hg hpi]
              unfold missed
              exact ⟨rows, h, hdeleteMiss hm hp⟩

theorem serve_nodup (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hnd : rows.Nodup) :
    ∃ rows', readTodos (serve req cat).1 = some rows' ∧ rows'.Nodup :=
  serve_by_verb req cat rows h (fun _ => hnd) (fun _ => hnd)
    (fun _ _ => by
      cases hutf : String.fromUTF8? req.body with
      | none => simpa [hutf] using hnd
      | some title => simpa [hutf] using postedRows_nodup rows title)
    (fun _ _ => by
      cases hdec : req.readJson >>= titleOf with
      | none => simpa [hdec] using hnd
      | some title => simpa [hdec] using postedRows_nodup rows title)
    (fun _ _ => hnd)
    (fun i _ _ => markedRows_nodup i rows hnd)
    (fun i _ _ => markedRows_nodup i rows hnd) (fun _ _ => hnd)
    (fun i _ _ => deletedRows_nodup i rows hnd)
    (fun i _ _ => deletedRows_nodup i rows hnd) (fun _ _ => hnd)
    (fun i _ _ => by
      cases hsign : signed cat with
      | none => simpa [hsign] using hnd
      | some name =>
        simpa [hsign] using publishedRows_nodup rows (readPrivate cat) name i)
    (fun i _ _ => by
      cases hsign : signed cat with
      | none => simpa [hsign] using hnd
      | some _ => simpa [hsign] using deletedRows_nodup i rows hnd)

theorem serve_keyed (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hk : keyed rows) :
    ∃ rows', readTodos (serve req cat).1 = some rows' ∧ keyed rows' :=
  serve_by_verb req cat rows h (fun _ => hk) (fun _ => hk)
    (fun _ _ => by
      cases hutf : String.fromUTF8? req.body with
      | none => simpa [hutf] using hk
      | some title => simpa [hutf] using postedRows_keyed rows hk title)
    (fun _ _ => by
      cases hdec : req.readJson >>= titleOf with
      | none => simpa [hdec] using hk
      | some title => simpa [hdec] using postedRows_keyed rows hk title)
    (fun _ _ => hk)
    (fun i _ _ => by
      rw [markedRows_keyed rows hk i]
      exact keyed_map_fst rows hk (markAt i) (fun p => fst_markAt i p))
    (fun i _ _ => by
      rw [markedRows_keyed rows hk i]
      exact keyed_map_fst rows hk (markAt i) (fun p => fst_markAt i p))
    (fun _ _ => hk) (fun i _ _ => deletedRows_keyed i rows hk)
    (fun i _ _ => deletedRows_keyed i rows hk) (fun _ _ => hk)
    (fun i _ _ => by
      cases hsign : signed cat with
      | none => simpa [hsign] using hk
      | some name =>
        simpa [hsign] using
          publishedRows_keyed rows (readPrivate cat) name i hk (readPrivate_nodup cat))
    (fun i _ _ => by
      cases hsign : signed cat with
      | none => simpa [hsign] using hk
      | some _ => simpa [hsign] using deletedRows_keyed i rows hk)

/-- A decoded `todos` relvar is still decoded after one match. -/
theorem serve_readable (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    ∃ rows', readTodos (serve req cat).1 = some rows' := by
  obtain ⟨rows', hrows, _⟩ :=
    serve_by_verb (P := fun _ => True) req cat rows h
      (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨rows', hrows⟩

theorem todo_put_idempotent : Idempotent todo .put := by
  intro cat req hm
  cases hread : readTodos cat with
  | none =>
    cases hp : matchSegs todoItemPath (splitAbs req.target.path) with
    | some p =>
      cases p with
      | mk i u =>
        cases u
        have h1 : (todo.step req cat).1 = cat := by
          rw [step_run req cat, serve_put_item req cat i hm hp, markDone_fst,
            markTodo_absent cat i hread]
        simp [h1]
    | none =>
      cases ha : matchSegs apiItemPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk i u =>
          cases u
          have h1 : (todo.step req cat).1 = cat := by
            rw [step_run req cat, serve_put_api req cat i hm hp ha, jsonItemPut_fst,
              markTodo_absent cat i hread]
          simp [h1]
      | none =>
        cases hpi : matchSegs privateItemPath (splitAbs req.target.path) with
        | some p =>
          cases p with
          | mk i u =>
            cases u
            rw [step_run req cat]
            have hs := serve_put_private req cat i hm hp ha hpi
            rw [hs, jsonPrivatePut_fst]
            rw [step_run req (putPrivate cat i).1]
            have hs2 := serve_put_private req (putPrivate cat i).1 i hm hp ha hpi
            rw [hs2, jsonPrivatePut_fst, putPrivate_idem]
        | none =>
          cases hcon : matchSegs concealPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk i u =>
              cases u
              rw [step_run req cat]
              have hs := serve_put_conceal req cat i hm hp ha hpi hcon
              rw [hs, jsonConceal_fst]
              rw [step_run req (postConceal cat i).1]
              have hs2 := serve_put_conceal req (postConceal cat i).1 i hm hp ha hpi hcon
              rw [hs2, jsonConceal_fst, postConceal_idem]
          | none =>
            have h1 : (todo.step req cat).1 = cat := by
              rw [step_run req cat, serve_put_miss req cat hm hp ha hpi hcon]
              unfold missed
              rfl
            simp [h1]
  | some rows =>
    rw [step_run req cat]
    cases hp : matchSegs todoItemPath (splitAbs req.target.path) with
    | some p =>
      cases p with
      | mk i u =>
        cases u
        have hs := serve_put_item req cat i hm hp
        rw [hs, markDone_fst]
        rw [step_run req (markTodo cat i)]
        have hs2 := serve_put_item req (markTodo cat i) i hm hp
        rw [hs2, markDone_fst, markTodo_idem]
    | none =>
      cases ha : matchSegs apiItemPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk i u =>
          cases u
          have hs := serve_put_api req cat i hm hp ha
          rw [hs, jsonItemPut_fst]
          rw [step_run req (markTodo cat i)]
          have hs2 := serve_put_api req (markTodo cat i) i hm hp ha
          rw [hs2, jsonItemPut_fst, markTodo_idem]
      | none =>
        cases hpi : matchSegs privateItemPath (splitAbs req.target.path) with
        | some p =>
          cases p with
          | mk i u =>
            cases u
            have hs := serve_put_private req cat i hm hp ha hpi
            rw [hs, jsonPrivatePut_fst]
            rw [step_run req (putPrivate cat i).1]
            have hs2 := serve_put_private req (putPrivate cat i).1 i hm hp ha hpi
            rw [hs2, jsonPrivatePut_fst, putPrivate_idem]
        | none =>
          cases hcon : matchSegs concealPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk i u =>
              cases u
              have hs := serve_put_conceal req cat i hm hp ha hpi hcon
              rw [hs, jsonConceal_fst]
              rw [step_run req (postConceal cat i).1]
              have hs2 := serve_put_conceal req (postConceal cat i).1 i hm hp ha hpi hcon
              rw [hs2, jsonConceal_fst, postConceal_idem]
          | none =>
            have hs := serve_put_miss req cat hm hp ha hpi hcon
            unfold missed at hs
            rw [hs, step_run req cat, hs]

/-- A request leaves id `i` alone: it does not delete that id, and it does not
conceal that id. Conceal is `PUT /api/todos/<i>/private`. An `/api/todos/<j>`
delete is the same command as `/todos/<j>`. -/
def spares (req : Request) (i : Nat) : Prop :=
  (req.method ≠ .delete ∨
    ((∀ j, matchSegs todoItemPath (splitAbs req.target.path) = some (j, ()) → j ≠ i) ∧
      (∀ j, matchSegs apiItemPath (splitAbs req.target.path) = some (j, ()) → j ≠ i))) ∧
  (req.method ≠ .put ∨
    ∀ j, matchSegs concealPath (splitAbs req.target.path) = some (j, ()) → j ≠ i)

theorem serve_keeps_done (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) (hk : keyed rows) (hd : doneAt rows i)
    (hs : spares req i) :
    ∃ rows', readTodos (serve req cat).1 = some rows' ∧ doneAt rows' i := by
  refine serve_by_verb (P := fun xs => doneAt xs i) req cat rows h
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; exact hd
  · intro _; exact hd
  · exact fun _ _ =>
      holds_decode (fun xs => doneAt xs i) rows (postedRows rows)
        (String.fromUTF8? req.body) hd (fun title => by
          unfold postedRows addQuery
          exact Crud.atKey_create i (fun t : Task => t.done = true) rows hk
            { title := title, done := false } hd)
  · exact fun _ _ =>
      holds_decode (fun xs => doneAt xs i) rows (postedRows rows)
        (req.readJson >>= titleOf) hd (fun title => by
          unfold postedRows addQuery
          exact Crud.atKey_create i (fun t : Task => t.done = true) rows hk
            { title := title, done := false } hd)
  · intro _ _; exact hd
  · intro j _ _
    rw [markedRows_keyed rows hk j]
    exact done_mark rows i j hd
  · intro j _ _
    rw [markedRows_keyed rows hk j]
    exact done_mark rows i j hd
  · intro _ _; exact hd
  · intro j hm hp
    have hne : j ≠ i := by
      cases hs.1 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.1 j hp
    unfold deletedRows dropQuery
    exact Crud.atKey_delete i j (fun t : Task => t.done = true) rows hk (Ne.symm hne) hd
  · intro j hm hp
    have hne : j ≠ i := by
      cases hs.1 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.2 j hp
    unfold deletedRows dropQuery
    exact Crud.atKey_delete i j (fun t : Task => t.done = true) rows hk (Ne.symm hne) hd
  · intro _ _; exact hd
  · intro j _ _
    cases hsign : signed cat with
    | none => simpa [hsign] using hd
    | some name =>
      cases hf : foundPrivate name j (readPrivate cat) with
      | none =>
        have hrows : publishedRows rows (readPrivate cat) name j = rows :=
          publishedRows_miss rows (readPrivate cat) name j
            (keyed_nodup rows hk) (readPrivate_nodup cat) hf
        simpa [hsign, hrows] using hd
      | some t =>
        have hrows : publishedRows rows (readPrivate cat) name j =
            rows ++ [(freshKey rows, t)] :=
          publishedRows_hit_keyed rows (readPrivate cat) name j t hk
            (readPrivate_nodup cat) hf
        simpa [hsign, hrows] using done_append rows i hd (freshKey rows, t)
  · intro j hm hp
    cases hsign : signed cat with
    | none => simpa [hsign] using hd
    | some _ =>
      have hne : j ≠ i := by
        cases hs.2 with
        | inl hmeth => exact absurd hm hmeth
        | inr hall => exact hall j hp
      have hdel : doneAt (deletedRows j rows) i := by
        unfold deletedRows dropQuery
        exact Crud.atKey_delete i j (fun t : Task => t.done = true) rows hk (Ne.symm hne) hd
      simpa [hsign] using hdel

theorem step_keeps_done (req : Request) (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hk : keyed rows) (hd : doneAt rows i)
    (hs : spares req i) :
    ∃ rows', readTodos (todo.step req cat).1 = some rows' ∧ keyed rows' ∧ doneAt rows' i := by
  obtain ⟨rows1, h1, hk1⟩ := serve_keyed req cat rows h hk
  obtain ⟨rows2, h2, hd2⟩ := serve_keeps_done req cat rows i h hk hd hs
  have hEq : some rows1 = some rows2 := by rw [← h1, h2]
  injection hEq with hsame
  subst hsame
  exact ⟨rows1, by rw [step_run req cat]; exact h1, hk1, hd2⟩

theorem done_sticks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hk : keyed rows) (hd : doneAt rows i)
    (reqs : List Request) (hs : ∀ req ∈ reqs, spares req i) :
    ∃ rows', readTodos (run todo cat reqs).1 = some rows' ∧ doneAt rows' i := by
  induction reqs generalizing cat rows with
  | nil =>
    exact ⟨rows, by simpa [run] using h, hd⟩
  | cons req reqs ih =>
    obtain ⟨rows1, h1, hk1, hd1⟩ :=
      step_keeps_done req cat rows i h hk hd (hs req List.mem_cons_self)
    have htail := ih (todo.step req cat).1 rows1 h1 hk1 hd1
      (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    simpa [run] using htail

theorem todo_init :
    todo.init = Catalog.write Catalog.empty rowCodec todosName
      (ofList ([] : List (Nat × Task))) := rfl

theorem init_rows : readTodos todo.init = some ([] : List (Nat × Task)) := by
  rw [todo_init, readTodos, Catalog.read_write]
  exact congrArg some (ofList_rows [] (by simp))

/-- From `todo.init`, every request list leaves a decoded `todos` relvar. -/
theorem app_readable (reqs : List Request) :
    ∃ rows, readTodos (run todo todo.init reqs).1 = some rows := by
  refine run_ind todo (fun cat => ∃ rows, readTodos cat = some rows) ?_ todo.init ?_ reqs
  · intro req cat hs
    obtain ⟨rows, h⟩ := hs
    rw [step_run req cat]
    exact serve_readable req cat rows h
  · exact ⟨[], init_rows⟩

theorem readOne_some (i : Nat) (rows : List (Nat × Task)) (t : Task)
    (hf : foundTask (Catalog.eval Catalog.empty (oneQuery (ofList rows) i)) = some t) :
    readOne i rows = (rows, htmlResponse Status.ok [] (todoPage [t])) := by
  unfold readOne foundItem
  split
  · next t' heq =>
    have : t' = t := by
      rw [heq] at hf
      exact Option.some.inj hf
    rw [this]
  · next heq =>
    rw [heq] at hf
    cases hf

theorem post_adds (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hi : indexed rows) :
    readTodos (todo.step (onPath .post todoListPath () title.toByteArray) cat).1 =
      some (rows ++ [(rows.length, { title := title, done := false })]) := by
  rw [step_run (onPath .post todoListPath () title.toByteArray) cat,
    serve_post_list_on title.toByteArray cat,
    postStep_some cat rows title title.toByteArray h (utf8_round title),
    add_rows rows hi title]

/-- `POST /todos` appends one open row at some id. The resulting keys are unique. -/
theorem post_opens (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hk : keyed rows) :
    ∃ i,
      readTodos (todo.step (onPath .post todoListPath () title.toByteArray) cat).1 =
        some (rows ++ [(i, { title := title, done := false })]) ∧
      keyed (rows ++ [(i, { title := title, done := false })]) := by
  refine ⟨freshKey rows, ?_, keyed_append_fresh rows hk _⟩
  rw [step_run (onPath .post todoListPath () title.toByteArray) cat,
    serve_post_list_on title.toByteArray cat,
    postStep_some cat rows title title.toByteArray h (utf8_round title),
    add_rows_keyed rows hk title]

theorem post_invalid (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hm : req.method = .post)
    (hp : matchSegs todoListPath (splitAbs req.target.path) = some ())
    (hbad : String.fromUTF8? req.body = none) :
    (todo.step req cat).1 = cat := by
  have hs := serve_post_list req cat hm hp
  have h1 : (postStep cat req.body).1 = cat := postStep_none cat req.body hbad
  exact step_kept req cat rows h (by rw [hs]; exact h1)

theorem post_root (body : ByteArray) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    (todo.step (Request.post Target.root body) cat).1 = cat := by
  have hl : matchSegs todoListPath (splitAbs "/") = none := by native_decide
  have ht : matchSegs tagPath (splitAbs "/") = none := by native_decide
  have ha : matchSegs apiListPath (splitAbs "/") = none := by native_decide
  have hg : matchSegs apiTagPath (splitAbs "/") = none := by native_decide
  have hu : matchSegs userPath (splitAbs "/") = none := by native_decide
  have hsess : matchSegs sessionPath (splitAbs "/") = none := by native_decide
  have hpriv : matchSegs privateListPath (splitAbs "/") = none := by native_decide
  have hpub : matchSegs publishPath (splitAbs "/") = none := by native_decide
  have hm : (Request.post Target.root body).method = .post := rfl
  have hpath : (Request.post Target.root body).target.path = "/" := rfl
  have hs := serve_post_miss (Request.post Target.root body) cat hm
    (by rw [hpath]; exact hl) (by rw [hpath]; exact ht)
    (by rw [hpath]; exact ha) (by rw [hpath]; exact hg)
    (by rw [hpath]; exact hu) (by rw [hpath]; exact hsess)
    (by rw [hpath]; exact hpriv) (by rw [hpath]; exact hpub)
  unfold missed at hs
  exact step_kept (Request.post Target.root body) cat rows h (by rw [hs])

theorem get_page (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    (todo.step (onPath .get todoListPath () ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get todoListPath () ByteArray.empty) cat).2 =
        htmlResponse Status.ok [] (viewPage rows (readTags cat)) := by
  have hstep := step_static (onPath .get todoListPath () ByteArray.empty) cat rows
    (htmlResponse Status.ok [] (viewPage rows (readTags cat))) h
    (serve_get_list_on cat rows h)
  exact ⟨by rw [hstep], by rw [hstep]⟩

theorem get_one (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hlt : i < rows.length) :
    (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat).2 =
        htmlResponse Status.ok [] (onePage rows[i].2 (tagsFor i (readTags cat))) := by
  have hf := foundItem_some rows hi i hlt
  have hs : serve (onPath .get todoItemPath (i, ()) ByteArray.empty) cat =
      (cat, htmlResponse Status.ok []
        (onePage rows[i].2 (tagsFor i (readTags cat)))) := by
    rw [serve_get_item_on i cat]
    unfold itemGet storedTodos
    simp [h, hf]
  have hstep := step_static (onPath .get todoItemPath (i, ()) ByteArray.empty) cat rows
    (htmlResponse Status.ok [] (onePage rows[i].2 (tagsFor i (readTags cat)))) h hs
  exact ⟨by rw [hstep], by rw [hstep]⟩

theorem read_keeps (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hm : req.method = .get ∨ req.method = .head) :
    (todo.step req cat).1 = cat :=
  step_kept req cat rows h (serve_get_rows req cat hm)

theorem put_marks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) :
    readTodos (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 =
      some (rows.map (markAt i)) := by
  rw [step_run (onPath .put todoItemPath (i, ()) ByteArray.empty) cat,
    serve_put_item_on i cat, markDone_rows cat rows h hi i]

theorem put_miss (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hle : rows.length ≤ i) :
    (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 = cat := by
  have hs := serve_put_item_on i cat
  have h1 : (markDone i cat).1 = cat := by
    rw [markDone_fst, markTodo_eq cat rows i h, markedRows_rows rows hi i,
      mark_id_miss rows hi i hle, saved_same]
  exact step_kept (onPath .put todoItemPath (i, ()) ByteArray.empty) cat rows h
    (by rw [hs]; exact h1)

theorem put_done_keeps (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hd : doneAt rows i) :
    (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 = cat := by
  have hs := serve_put_item_on i cat
  have hlt := done_lt rows hi i hd
  obtain ⟨t, hmem, hdone⟩ := hd
  have hpair : rows[i] = (i, t) := by
    have hp : (i, t) ∈ rows.filter (fun q => q.1 == i) := by
      rw [List.mem_filter]
      exact ⟨hmem, (beq_iff_eq).mpr rfl⟩
    exact (filter_mem_eq rows hi i hlt hp).symm
  have hd2 : rows[i].2.done = true := by
    rw [hpair]
    exact hdone
  have h1 : (markDone i cat).1 = cat := by
    rw [markDone_fst, markTodo_eq cat rows i h, markedRows_rows rows hi i,
      mark_id_done rows hi i hlt hd2, saved_same]
  exact step_kept (onPath .put todoItemPath (i, ()) ByteArray.empty) cat rows h
    (by rw [hs]; exact h1)

theorem delete_removes (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hlt : i < rows.length) :
    readTodos (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1 =
      some (rows.eraseIdx i) ∧
      tasksOf (rows.eraseIdx i) = (tasksOf rows).eraseIdx i := by
  have hdel : deletedRows i rows = rows.eraseIdx i := by
    rw [deletedRows_hit i rows hi hlt, drop_rows rows hi i hlt]
  refine ⟨?_, tasks_drop rows i⟩
  rw [step_run (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat,
    serve_delete_item_on i cat]
  unfold itemDelete
  rw [deleteItem_fst, read_deleteTodo cat rows i h, hdel]

theorem delete_miss (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hle : rows.length ≤ i) :
    (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1 = cat := by
  have hs := serve_delete_item_on i cat
  have h1 : (deleteItem i cat).1 = cat := by
    rw [deleteItem_fst, deleteTodo_miss cat rows i h hi hle]
  exact step_kept (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat rows h
    (by rw [hs]; unfold itemDelete; exact h1)

theorem get_after_post (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hi : indexed rows) :
    let posted := (todo.step (onPath .post todoListPath () title.toByteArray) cat).1
    let added := rows ++ [(rows.length, { title := title, done := false })]
    (todo.step (onPath .get todoListPath () ByteArray.empty) posted).2.body =
      (render (viewPage added (readTags posted))).toByteArray ∧
      WellFormed (render (viewPage added (readTags posted))) ∧
      HasText (viewPage added (readTags posted)) title := by
  intro posted added
  have hpost := post_adds title cat rows h hi
  have hpage := get_page posted added hpost
  have htask : (rows.length, { title := title, done := false }) ∈ added := by
    unfold added
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨?_, view_wellFormed added (readTags posted),
    view_hasText added (readTags posted) _ htask⟩
  rw [hpage.2]
  exact (htmlResponse_wraps Status.ok [] (viewPage added (readTags posted))).2.2

theorem post_tag_adds (name : String) (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hlt : i < rows.length)
    (hfresh : (i, name) ∉ readTags cat) :
    let req := onPath .post tagPath (i, ()) name.toByteArray
    readTodos (todo.step req cat).1 = some rows ∧
      readTags (todo.step req cat).1 = (i, name) :: readTags cat ∧
      (todo.step req cat).2 =
        htmlResponse Status.ok [] (viewPage rows ((i, name) :: readTags cat)) := by
  intro req
  have hbody : String.fromUTF8? name.toByteArray = some name := utf8_round name
  have hf := foundItem_some rows hi i hlt
  have hnd := readTags_nodup cat
  have hrows : Catalog.eval Catalog.empty (ofList (readTags cat)) = readTags cat :=
    ofList_rows (readTags cat) hnd
  have hadded : addedTags i rows (readTags cat) name =
      (i, name) :: readTags cat := by
    rw [addedTags_hit i rows (readTags cat) name hi hlt,
      insert_fresh (ofList (readTags cat)) (i, name) (by rw [hrows]; exact hfresh), hrows]
  have hitem : foundItem i (storedTodos cat) = some rows[i].2 := by
    simpa [storedTodos, h] using hf
  have hname := postName_accept cat i name hitem
  have hstore : storedTodos (addTag cat i name) = rows := by
    simp [storedTodos, readTodos_addTag cat rows i name h]
  simp only [req]
  rw [step_run (onPath .post tagPath (i, ()) name.toByteArray) cat,
    serve_post_tag_on i name.toByteArray cat]
  unfold tagPost htmlVerdict verdictStatus
  simp [onPath_body .post tagPath (i, ()) name.toByteArray, hbody, hname,
    readTodos_addTag cat rows i name h, readTags_addTag cat rows i name h, hadded, hstore]

theorem post_tag_keeps (name : String) (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hlt : i < rows.length)
    (hmem : (i, name) ∈ readTags cat) :
    (todo.step (onPath .post tagPath (i, ()) name.toByteArray) cat).1 = cat := by
  have hrows : Catalog.eval Catalog.empty (ofList (readTags cat)) = readTags cat :=
    ofList_rows (readTags cat) (readTags_nodup cat)
  have hadded : addedTags i rows (readTags cat) name = readTags cat := by
    rw [addedTags_hit i rows (readTags cat) name hi hlt,
      insert_seen (ofList (readTags cat)) (i, name) (by rw [hrows]; exact hmem), hrows]
  have hitem : foundItem i (storedTodos cat) = some rows[i].2 := by
    simpa [storedTodos, h] using foundItem_some rows hi i hlt
  have hname := postName_accept cat i name hitem
  have hs := serve_post_tag_on i name.toByteArray cat
  exact step_kept (onPath .post tagPath (i, ()) name.toByteArray) cat rows h (by
    rw [hs]
    unfold tagPost
    simp [onPath_body .post tagPath (i, ()) name.toByteArray, utf8_round name, hname]
    exact addTag_kept cat rows i name h hadded)

theorem post_tag_miss (name : String) (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hle : rows.length ≤ i) :
    (todo.step (onPath .post tagPath (i, ()) name.toByteArray) cat).1 = cat := by
  have hitem : foundItem i (storedTodos cat) = none := by
    simpa [storedTodos, h] using foundItem_none rows hi i hle
  have hs := serve_post_tag_on i name.toByteArray cat
  exact step_kept (onPath .post tagPath (i, ()) name.toByteArray) cat rows h (by
    rw [hs]
    unfold tagPost
    simp [onPath_body .post tagPath (i, ()) name.toByteArray, utf8_round name,
      postName_absent cat i (some name) hitem])

theorem delete_tag_drops (name : String) (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hlt : i < rows.length) :
    let req := onPath .delete tagPath (i, ()) name.toByteArray
    readTodos (todo.step req cat).1 = some rows ∧
      readTags (todo.step req cat).1 =
        Catalog.eval Catalog.empty
          (delete (ofList (readTags cat)) (fun p => p.1 == i && p.2 == name)) := by
  intro req
  have hrem : removedTags i rows (readTags cat) name =
      Catalog.eval Catalog.empty
        (delete (ofList (readTags cat)) (fun p => p.1 == i && p.2 == name)) := by
    rw [removedTags_hit i rows (readTags cat) name hi hlt]
  have hitem : foundItem i (storedTodos cat) = some rows[i].2 := by
    simpa [storedTodos, h] using foundItem_some rows hi i hlt
  simp only [req]
  rw [step_run (onPath .delete tagPath (i, ()) name.toByteArray) cat,
    serve_delete_tag_on i name.toByteArray cat]
  unfold tagDelete
  simp [onPath_body .delete tagPath (i, ()) name.toByteArray, utf8_round name,
    dropName_some cat i name hitem]
  refine ⟨readTodos_removeTag cat rows i name h, ?_⟩
  rw [readTags_removeTag cat rows i name h, hrem]

theorem serve_post_api_on (doc : Json) (cat : Catalog) :
    serve (onJson .post apiListPath () doc) cat =
      jsonListPost () (onJson .post apiListPath () doc) cat :=
  serve_post_api (onJson .post apiListPath () doc) cat
    (onJson_method .post apiListPath () doc)
    (onJson_miss todoListPath apiListPath () .post doc list_miss_api)
    (onJson_miss tagPath apiListPath () .post doc tag_miss_api_list)
    (onJson_match apiListPath () .post doc)

theorem serve_get_api_on (cat : Catalog) :
    serve (onPath .get apiListPath () ByteArray.empty) cat =
      jsonListGet () (onPath .get apiListPath () ByteArray.empty) cat :=
  serve_get_api (onPath .get apiListPath () ByteArray.empty) cat
    (Or.inl (onPath_method .get apiListPath () ByteArray.empty))
    (onPath_miss todoListPath apiListPath () .get ByteArray.empty list_miss_api)
    (onPath_miss todoItemPath apiListPath () .get ByteArray.empty item_miss_api_list)
    (onPath_miss tagPath apiListPath () .get ByteArray.empty tag_miss_api_list)
    (onPath_match apiListPath () .get ByteArray.empty)

theorem serve_get_api_item_on (i : Nat) (cat : Catalog) :
    serve (onPath .get apiItemPath (i, ()) ByteArray.empty) cat =
      jsonItemGet (i, ()) (onPath .get apiItemPath (i, ()) ByteArray.empty) cat :=
  serve_get_api_item (onPath .get apiItemPath (i, ()) ByteArray.empty) cat i
    (Or.inl (onPath_method .get apiItemPath (i, ()) ByteArray.empty))
    (onPath_miss todoListPath apiItemPath (i, ()) .get ByteArray.empty (list_miss_api_item i))
    (onPath_miss todoItemPath apiItemPath (i, ()) .get ByteArray.empty (item_miss_api i))
    (onPath_miss tagPath apiItemPath (i, ()) .get ByteArray.empty (tag_miss_api_item i))
    (onPath_miss apiListPath apiItemPath (i, ()) .get ByteArray.empty (api_list_miss_item i))
    (onPath_match apiItemPath (i, ()) .get ByteArray.empty)

theorem serve_get_tag_on (i : Nat) (cat : Catalog) :
    serve (onPath .get tagPath (i, ()) ByteArray.empty) cat =
      tagGet (i, ()) (onPath .get tagPath (i, ()) ByteArray.empty) cat :=
  serve_get_tag (onPath .get tagPath (i, ()) ByteArray.empty) cat i
    (Or.inl (onPath_method .get tagPath (i, ()) ByteArray.empty))
    (onPath_miss todoListPath tagPath (i, ()) .get ByteArray.empty (tag_miss_list i))
    (onPath_miss todoItemPath tagPath (i, ()) .get ByteArray.empty (tag_miss_item i))
    (onPath_match tagPath (i, ()) .get ByteArray.empty)

theorem serve_get_api_tag_on (i : Nat) (cat : Catalog) :
    serve (onPath .get apiTagPath (i, ()) ByteArray.empty) cat =
      jsonTagGet (i, ()) (onPath .get apiTagPath (i, ()) ByteArray.empty) cat :=
  serve_get_api_tag (onPath .get apiTagPath (i, ()) ByteArray.empty) cat i
    (Or.inl (onPath_method .get apiTagPath (i, ()) ByteArray.empty))
    (onPath_miss todoListPath apiTagPath (i, ()) .get ByteArray.empty (list_miss_api_tag i))
    (onPath_miss todoItemPath apiTagPath (i, ()) .get ByteArray.empty (item_miss_api_tag i))
    (onPath_miss tagPath apiTagPath (i, ()) .get ByteArray.empty (tag_miss_api_tag i))
    (onPath_miss apiListPath apiTagPath (i, ()) .get ByteArray.empty (api_list_miss_tag i))
    (onPath_miss apiItemPath apiTagPath (i, ()) .get ByteArray.empty (api_item_miss_tag i))
    (onPath_match apiTagPath (i, ()) .get ByteArray.empty)

theorem serve_put_api_on (i : Nat) (cat : Catalog) :
    serve (onPath .put apiItemPath (i, ()) ByteArray.empty) cat =
      jsonItemPut (i, ()) (onPath .put apiItemPath (i, ()) ByteArray.empty) cat :=
  serve_put_api (onPath .put apiItemPath (i, ()) ByteArray.empty) cat i
    (onPath_method .put apiItemPath (i, ()) ByteArray.empty)
    (onPath_miss todoItemPath apiItemPath (i, ()) .put ByteArray.empty (item_miss_api i))
    (onPath_match apiItemPath (i, ()) .put ByteArray.empty)

theorem api_post_adds (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hi : indexed rows) :
    readTodos (todo.step (onJson .post apiListPath () (titleJson title)) cat).1 =
      some (rows ++ [(rows.length, { title := title, done := false })]) := by
  have hdec : (onJson .post apiListPath () (titleJson title)).readJson >>= titleOf =
      some title := by
    rw [onJson_read]
    simpa using titleOf_title title
  rw [step_run (onJson .post apiListPath () (titleJson title)) cat,
    serve_post_api_on (titleJson title) cat,
    jsonListPost_some (onJson .post apiListPath () (titleJson title)) cat title hdec,
    read_postTodos cat rows title h]
  unfold postedRows
  rw [add_rows rows hi title]

/-- JSON text without `Content-Type: application/json` does not add an item. -/
theorem api_post_raw (body : ByteArray) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    (todo.step (onPath .post apiListPath () body) cat).1 = cat := by
  have hdec : (onPath .post apiListPath () body).readJson >>= titleOf = none := by
    simp [Request.readJson, onPath, lookup]
  have hs := serve_post_api (onPath .post apiListPath () body) cat
    (onPath_method .post apiListPath () body)
    (onPath_miss todoListPath apiListPath () .post body list_miss_api)
    (onPath_miss tagPath apiListPath () .post body tag_miss_api_list)
    (onPath_match apiListPath () .post body)
  exact step_kept (onPath .post apiListPath () body) cat rows h
    (by rw [hs]; exact jsonListPost_none (onPath .post apiListPath () body) cat hdec)

theorem api_get_list (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    (todo.step (onPath .get apiListPath () ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get apiListPath () ByteArray.empty) cat).2 =
        jsonResponse Status.ok [] (rowsJson rows (readTags cat)) := by
  have hs : serve (onPath .get apiListPath () ByteArray.empty) cat =
      (cat, jsonResponse Status.ok [] (rowsJson rows (readTags cat))) := by
    rw [serve_get_api_on cat]
    unfold jsonListGet storedTodos
    simp [h]
  have hstep := step_static (onPath .get apiListPath () ByteArray.empty) cat rows
    (jsonResponse Status.ok [] (rowsJson rows (readTags cat))) h hs
  exact ⟨by rw [hstep], by rw [hstep]⟩

theorem api_put_marks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) :
    readTodos (todo.step (onPath .put apiItemPath (i, ()) ByteArray.empty) cat).1 =
      some (rows.map (markAt i)) := by
  rw [step_run (onPath .put apiItemPath (i, ()) ByteArray.empty) cat,
    serve_put_api_on i cat, jsonItemPut_fst, read_markTodo cat rows i h,
    markedRows_rows rows hi i]

theorem delete_drops_tags (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hlt : i < rows.length) :
    readTags (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1 =
      Catalog.eval Catalog.empty (dropTags (ofList (readTags cat)) i) := by
  rw [step_run (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat,
    serve_delete_item_on i cat]
  unfold itemDelete
  rw [deleteItem_fst, readTags_deleteTodo cat rows i h,
    deletedTags_hit i rows (readTags cat) hi hlt]

theorem serve_post_user_on (doc : Json) (cat : Catalog) :
    serve (onJson .post userPath () doc) cat =
      jsonSignUp () (onJson .post userPath () doc) cat :=
  serve_post_user (onJson .post userPath () doc) cat
    (onJson_method .post userPath () doc)
    (onJson_miss todoListPath userPath () .post doc list_miss_user)
    (onJson_miss tagPath userPath () .post doc tag_miss_user)
    (onJson_miss apiListPath userPath () .post doc api_list_miss_user)
    (onJson_miss apiTagPath userPath () .post doc api_tag_miss_user)
    (onJson_match userPath () .post doc)

theorem serve_post_session_on (doc : Json) (cat : Catalog) :
    serve (onJson .post sessionPath () doc) cat =
      jsonSignIn () (onJson .post sessionPath () doc) cat :=
  serve_post_session (onJson .post sessionPath () doc) cat
    (onJson_method .post sessionPath () doc)
    (onJson_miss todoListPath sessionPath () .post doc list_miss_session)
    (onJson_miss tagPath sessionPath () .post doc tag_miss_session)
    (onJson_miss apiListPath sessionPath () .post doc api_list_miss_session)
    (onJson_miss apiTagPath sessionPath () .post doc api_tag_miss_session)
    (onJson_miss userPath sessionPath () .post doc user_miss_session)
    (onJson_match sessionPath () .post doc)

theorem sign_up_adds (name secret : String) (cat : Catalog) (husers : readUsers cat = []) :
    readUsers (todo.step (onJson .post userPath () (credJson name secret)) cat).1 =
      [{ name := name, secret := secret }] ∧
    (todo.step (onJson .post userPath () (credJson name secret)) cat).2.status = Status.ok ∧
    (todo.step (onJson .post userPath () (credJson name secret)) cat).2.body =
      (Json.render (userJson name)).toByteArray := by
  have hdec : (onJson .post userPath () (credJson name secret)).readJson >>= credOf =
      some (name, secret) := by
    rw [onJson_read]
    simpa using credOf_cred name secret
  have hopen := openAccount_fresh cat name secret husers
  have hstep : todo.step (onJson .post userPath () (credJson name secret)) cat =
      jsonSignUp () (onJson .post userPath () (credJson name secret)) cat := by
    rw [step_run (onJson .post userPath () (credJson name secret)) cat,
      serve_post_user_on (credJson name secret) cat]
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep]
    unfold jsonSignUp
    simp [hdec, hopen, signUp_fresh cat name secret husers]
  · rw [hstep]
    unfold jsonSignUp jsonVerdict verdictStatus
    simp [hdec, hopen, jsonResponse]
  · rw [hstep]
    unfold jsonSignUp jsonVerdict verdictStatus
    simp [hdec, hopen, jsonResponse]

theorem sign_up_taken (name secret : String) (cat : Catalog)
    (h : (readUsers cat).any (nameIs name) = true) :
    (todo.step (onJson .post userPath () (credJson name secret)) cat).1 = cat ∧
      (todo.step (onJson .post userPath () (credJson name secret)) cat).2.status =
        Status.conflict := by
  have hdec : (onJson .post userPath () (credJson name secret)).readJson >>= credOf =
      some (name, secret) := by
    rw [onJson_read]
    simpa using credOf_cred name secret
  have hopen := openAccount_taken cat name secret h
  have hstep : todo.step (onJson .post userPath () (credJson name secret)) cat =
      jsonSignUp () (onJson .post userPath () (credJson name secret)) cat := by
    rw [step_run (onJson .post userPath () (credJson name secret)) cat,
      serve_post_user_on (credJson name secret) cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonSignUp
    simp [hdec, hopen]
  · rw [hstep]
    unfold jsonSignUp jsonVerdict verdictStatus
    simp [hdec, hopen, jsonResponse]

theorem sign_in_opens (name secret : String) (cat : Catalog)
    (h : readUsers cat = [{ name := name, secret := secret }]) :
    readSession (todo.step (onJson .post sessionPath () (credJson name secret)) cat).1 = [name] ∧
      readUsers (todo.step (onJson .post sessionPath () (credJson name secret)) cat).1 =
        readUsers cat ∧
      (todo.step (onJson .post sessionPath () (credJson name secret)) cat).2.status =
        Status.ok ∧
      (todo.step (onJson .post sessionPath () (credJson name secret)) cat).2.body =
        (Json.render (userJson name)).toByteArray := by
  have hdec : (onJson .post sessionPath () (credJson name secret)).readJson >>= credOf =
      some (name, secret) := by
    rw [onJson_read]
    simpa using credOf_cred name secret
  have hopen := openSession_accept cat name secret h
  have hstep : todo.step (onJson .post sessionPath () (credJson name secret)) cat =
      jsonSignIn () (onJson .post sessionPath () (credJson name secret)) cat := by
    rw [step_run (onJson .post sessionPath () (credJson name secret)) cat,
      serve_post_session_on (credJson name secret) cat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep]
    unfold jsonSignIn
    simp [hdec, hopen, signIn_session cat name secret h]
  · rw [hstep]
    unfold jsonSignIn
    simp [hdec, hopen, readUsers_signIn cat name secret, h]
  · rw [hstep]
    unfold jsonSignIn jsonVerdict verdictStatus
    simp [hdec, hopen, jsonResponse]
  · rw [hstep]
    unfold jsonSignIn jsonVerdict verdictStatus
    simp [hdec, hopen, jsonResponse]

theorem sign_in_miss (name secret other : String) (cat : Catalog)
    (husers : readUsers cat = [{ name := name, secret := secret }])
    (hdiff : ¬ other = secret) :
    (todo.step (onJson .post sessionPath () (credJson name other)) cat).1 = cat ∧
      (todo.step (onJson .post sessionPath () (credJson name other)) cat).2.status =
        Status.notFound := by
  have hdec : (onJson .post sessionPath () (credJson name other)).readJson >>= credOf =
      some (name, other) := by
    rw [onJson_read]
    simpa using credOf_cred name other
  have hopen := openSession_wrong cat name secret other husers hdiff
  have hstep : todo.step (onJson .post sessionPath () (credJson name other)) cat =
      jsonSignIn () (onJson .post sessionPath () (credJson name other)) cat := by
    rw [step_run (onJson .post sessionPath () (credJson name other)) cat,
      serve_post_session_on (credJson name other) cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonSignIn
    simp [hdec, hopen]
  · rw [hstep]
    unfold jsonSignIn jsonVerdict verdictStatus
    simp [hdec, hopen, jsonResponse]

theorem serve_post_private_on (doc : Json) (cat : Catalog) :
    serve (onJson .post privateListPath () doc) cat =
      jsonPrivatePost () (onJson .post privateListPath () doc) cat :=
  serve_post_private (onJson .post privateListPath () doc) cat
    (onJson_method .post privateListPath () doc)
    (onJson_miss todoListPath privateListPath () .post doc list_miss_private)
    (onJson_miss tagPath privateListPath () .post doc tag_miss_private)
    (onJson_miss apiListPath privateListPath () .post doc api_list_miss_private)
    (onJson_miss apiTagPath privateListPath () .post doc api_tag_miss_private)
    (onJson_miss userPath privateListPath () .post doc user_miss_private)
    (onJson_miss sessionPath privateListPath () .post doc session_miss_private)
    (onJson_match privateListPath () .post doc)

theorem serve_get_private_on (method : Method) (cat : Catalog)
    (hm : method = .get ∨ method = .head) :
    serve (onPath method privateListPath () ByteArray.empty) cat =
      jsonPrivateGet () (onPath method privateListPath () ByteArray.empty) cat :=
  serve_get_private (onPath method privateListPath () ByteArray.empty) cat
    (by
      have hmeth := onPath_method method privateListPath () ByteArray.empty
      cases hm with
      | inl h => exact Or.inl (h ▸ hmeth)
      | inr h => exact Or.inr (h ▸ hmeth))
    (onPath_miss todoListPath privateListPath () method ByteArray.empty list_miss_private)
    (onPath_segsMiss todoItemPath privateListPath () method ByteArray.empty
      (by unfold todoItemPath privateListPath; native_decide))
    (onPath_miss tagPath privateListPath () method ByteArray.empty tag_miss_private)
    (onPath_miss apiListPath privateListPath () method ByteArray.empty api_list_miss_private)
    (onPath_segsMiss apiItemPath privateListPath () method ByteArray.empty
      (by unfold apiItemPath privateListPath todoItemPath; native_decide))
    (onPath_miss apiTagPath privateListPath () method ByteArray.empty api_tag_miss_private)
    (onPath_match privateListPath () method ByteArray.empty)

theorem serve_put_private_on (i : Nat) (cat : Catalog) :
    serve (onPath .put privateItemPath (i, ()) ByteArray.empty) cat =
      jsonPrivatePut (i, ()) (onPath .put privateItemPath (i, ()) ByteArray.empty) cat :=
  serve_put_private (onPath .put privateItemPath (i, ()) ByteArray.empty) cat i
    (onPath_method .put privateItemPath (i, ()) ByteArray.empty)
    (onPath_miss todoItemPath privateItemPath (i, ()) .put ByteArray.empty (item_miss_private i))
    (onPath_miss apiItemPath privateItemPath (i, ()) .put ByteArray.empty
      (api_item_miss_private i))
    (onPath_match privateItemPath (i, ()) .put ByteArray.empty)

/-- A signed-in user stores one private row. Public todos stay. The document is that user's rows. -/
theorem private_post_adds (name title : String) (cat : Catalog)
    (hs : readSession cat = [name]) (hp : readPrivate cat = []) :
    readPrivate (todo.step (onJson .post privateListPath () (titleJson title)) cat).1 =
      [(0, (name, { title := title, done := false }))] ∧
    readTodos (todo.step (onJson .post privateListPath () (titleJson title)) cat).1 =
      readTodos cat ∧
    (todo.step (onJson .post privateListPath () (titleJson title)) cat).2.status = Status.ok ∧
    (todo.step (onJson .post privateListPath () (titleJson title)) cat).2.body =
      (Json.render (rowsJson [(0, { title := title, done := false })] [])).toByteArray := by
  have hdec : (onJson .post privateListPath () (titleJson title)).readJson >>= titleOf =
      some title := by
    rw [onJson_read]
    simpa using titleOf_title title
  have hopen := postPrivate_accept cat name title hs
  have hstep : todo.step (onJson .post privateListPath () (titleJson title)) cat =
      jsonPrivatePost () (onJson .post privateListPath () (titleJson title)) cat := by
    rw [step_run (onJson .post privateListPath () (titleJson title)) cat,
      serve_post_private_on (titleJson title) cat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep]
    unfold jsonPrivatePost
    simp [hdec, hopen, addPrivate_fresh cat name title hp]
  · rw [hstep]
    unfold jsonPrivatePost
    simp [hdec, hopen, readTodos_addPrivate]
  · rw [hstep]
    unfold jsonPrivatePost jsonVerdict verdictStatus
    simp [hdec, hopen, jsonResponse]
  · rw [hstep]
    unfold jsonPrivatePost jsonVerdict verdictStatus privateRows signed
    simp [hdec, hopen, jsonResponse, readSession_addPrivate, hs,
      addPrivate_fresh cat name title hp, mine_fresh]

/-- No session leaves the catalog and answers 401. -/
theorem private_post_unsigned (title : String) (cat : Catalog) (h : readSession cat = []) :
    (todo.step (onJson .post privateListPath () (titleJson title)) cat).1 = cat ∧
      (todo.step (onJson .post privateListPath () (titleJson title)) cat).2.status =
        Status.unauthorized := by
  have hdec : (onJson .post privateListPath () (titleJson title)).readJson >>= titleOf =
      some title := by
    rw [onJson_read]
    simpa using titleOf_title title
  have hopen := postPrivate_unsigned cat title h
  have hstep : todo.step (onJson .post privateListPath () (titleJson title)) cat =
      jsonPrivatePost () (onJson .post privateListPath () (titleJson title)) cat := by
    rw [step_run (onJson .post privateListPath () (titleJson title)) cat,
      serve_post_private_on (titleJson title) cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonPrivatePost
    simp [hdec, hopen]
  · rw [hstep]
    unfold jsonPrivatePost jsonVerdict verdictStatus
    simp [hdec, hopen, jsonResponse]

/-- A body that is not a title is 400 and writes nothing. -/
theorem private_post_bad (cat : Catalog) :
    (todo.step (onJson .post privateListPath () (.obj [("done", .bool false)])) cat).1 = cat ∧
      (todo.step (onJson .post privateListPath () (.obj [("done", .bool false)])) cat).2.status =
        Status.badRequest := by
  have hdec : (onJson .post privateListPath () (.obj [("done", .bool false)])).readJson >>=
      titleOf = none := by
    rw [onJson_read]
    unfold titleOf Json.get
    simp [Json.get.lookup]
  have hstep : todo.step (onJson .post privateListPath () (.obj [("done", .bool false)])) cat =
      jsonPrivatePost () (onJson .post privateListPath () (.obj [("done", .bool false)])) cat := by
    rw [step_run (onJson .post privateListPath () (.obj [("done", .bool false)])) cat,
      serve_post_private_on (.obj [("done", .bool false)]) cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonPrivatePost
    simp [hdec, postPrivate_invalid]
  · rw [hstep]
    unfold jsonPrivatePost jsonVerdict verdictStatus
    simp [hdec, postPrivate_invalid, jsonResponse]

/-- `GET /api/private` returns that user's rows and leaves the catalog. `HEAD` has the same body. -/
theorem private_get (name : String) (cat : Catalog) (hs : readSession cat = [name]) :
    (todo.step (onPath .get privateListPath () ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get privateListPath () ByteArray.empty) cat).2.body =
        (Json.render (rowsJson (mine name (readPrivate cat)) [])).toByteArray ∧
      (todo.step (onPath .head privateListPath () ByteArray.empty) cat).2.body =
        (todo.step (onPath .get privateListPath () ByteArray.empty) cat).2.body := by
  have hg := serve_get_private_on .get cat (Or.inl rfl)
  have hh := serve_get_private_on .head cat (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [step_run (onPath .get privateListPath () ByteArray.empty) cat, hg]
    unfold jsonPrivateGet signed
    simp [hs]
  · rw [step_run (onPath .get privateListPath () ByteArray.empty) cat, hg]
    unfold jsonPrivateGet signed
    simp [hs, jsonResponse]
  · rw [step_run (onPath .head privateListPath () ByteArray.empty) cat, hh,
      step_run (onPath .get privateListPath () ByteArray.empty) cat, hg]
    unfold jsonPrivateGet signed
    simp [hs, jsonResponse]

/-- A missing private index is 404 and writes nothing. -/
theorem private_put_miss (name : String) (i : Nat) (cat : Catalog)
    (hs : readSession cat = [name]) (h : foundPrivate name i (readPrivate cat) = none) :
    (todo.step (onPath .put privateItemPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .put privateItemPath (i, ()) ByteArray.empty) cat).2.status =
        Status.notFound := by
  have hput := putPrivate_miss cat name i hs h
  have hstep : todo.step (onPath .put privateItemPath (i, ()) ByteArray.empty) cat =
      jsonPrivatePut (i, ()) (onPath .put privateItemPath (i, ()) ByteArray.empty) cat := by
    rw [step_run (onPath .put privateItemPath (i, ()) ByteArray.empty) cat,
      serve_put_private_on i cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonPrivatePut
    simp [hput]
  · rw [hstep]
    unfold jsonPrivatePut jsonVerdict verdictStatus
    simp [hput, jsonResponse]

theorem serve_post_publish_on (i : Nat) (cat : Catalog) :
    serve (onPath .post publishPath (i, ()) ByteArray.empty) cat =
      jsonPublish (i, ()) (onPath .post publishPath (i, ()) ByteArray.empty) cat :=
  serve_post_publish (onPath .post publishPath (i, ()) ByteArray.empty) cat i
    (onPath_method .post publishPath (i, ()) ByteArray.empty)
    (onPath_miss todoListPath publishPath (i, ()) .post ByteArray.empty (list_miss_publish i))
    (onPath_miss tagPath publishPath (i, ()) .post ByteArray.empty (tag_miss_publish i))
    (onPath_miss apiListPath publishPath (i, ()) .post ByteArray.empty (api_list_miss_publish i))
    (onPath_miss apiTagPath publishPath (i, ()) .post ByteArray.empty (api_tag_miss_publish i))
    (onPath_miss userPath publishPath (i, ()) .post ByteArray.empty (user_miss_publish i))
    (onPath_miss sessionPath publishPath (i, ()) .post ByteArray.empty (session_miss_publish i))
    (onPath_miss privateListPath publishPath (i, ()) .post ByteArray.empty
      (private_list_miss_publish i))
    (onPath_match publishPath (i, ()) .post ByteArray.empty)

theorem serve_put_conceal_on (i : Nat) (cat : Catalog) :
    serve (onPath .put concealPath (i, ()) ByteArray.empty) cat =
      jsonConceal (i, ()) (onPath .put concealPath (i, ()) ByteArray.empty) cat :=
  serve_put_conceal (onPath .put concealPath (i, ()) ByteArray.empty) cat i
    (onPath_method .put concealPath (i, ()) ByteArray.empty)
    (onPath_miss todoItemPath concealPath (i, ()) .put ByteArray.empty (item_miss_conceal i))
    (onPath_miss apiItemPath concealPath (i, ()) .put ByteArray.empty (api_item_miss_conceal i))
    (onPath_miss privateItemPath concealPath (i, ()) .put ByteArray.empty
      (private_item_miss_conceal i))
    (onPath_match concealPath (i, ()) .put ByteArray.empty)

/-- Publishing the signed-in user's only private item appends it and clears that list. -/
theorem publish_adds (name : String) (t : Task) (cat : Catalog)
    (hs : readSession cat = [name]) (hpub : readTodos cat = some [])
    (hp : readPrivate cat = [(0, (name, t))]) (htag : readTags cat = []) :
    readTodos (todo.step (onPath .post publishPath (0, ()) ByteArray.empty) cat).1 =
      some [(0, t)] ∧
    readPrivate (todo.step (onPath .post publishPath (0, ()) ByteArray.empty) cat).1 = [] ∧
    readTags (todo.step (onPath .post publishPath (0, ()) ByteArray.empty) cat).1 = [] ∧
    (todo.step (onPath .post publishPath (0, ()) ByteArray.empty) cat).2.status = Status.ok ∧
    (todo.step (onPath .post publishPath (0, ()) ByteArray.empty) cat).2.body =
      (Json.render (rowsJson [(0, t)] [])).toByteArray := by
  have hsign : signed cat = some name := by
    unfold signed
    simp [hs]
  have hf : foundPrivate name 0 (readPrivate cat) = some t := by
    rw [hp]
    exact foundPrivate_one name 0 t
  have hcmd := postPublish_accept cat name 0 t hsign hf
  have hstep : todo.step (onPath .post publishPath (0, ()) ByteArray.empty) cat =
      jsonPublish (0, ()) (onPath .post publishPath (0, ()) ByteArray.empty) cat := by
    rw [step_run (onPath .post publishPath (0, ()) ByteArray.empty) cat,
      serve_post_publish_on 0 cat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]
    unfold jsonPublish
    simp [hcmd, publish_public_one cat name t hpub hp]
  · rw [hstep]
    unfold jsonPublish
    simp [hcmd, publish_private_clears cat name t hp]
  · rw [hstep]
    unfold jsonPublish
    simp [hcmd, readTags_publishPrivate, htag]
  · rw [hstep]
    unfold jsonPublish jsonVerdict verdictStatus
    simp [hcmd, jsonResponse]
  · rw [hstep]
    unfold jsonPublish jsonVerdict verdictStatus storedTodos
    simp [hcmd, jsonResponse, publish_public_one cat name t hpub hp,
      readTags_publishPrivate, htag]

/-- No session leaves the catalog and answers 401. -/
theorem publish_unsigned (i : Nat) (cat : Catalog) (h : readSession cat = []) :
    (todo.step (onPath .post publishPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .post publishPath (i, ()) ByteArray.empty) cat).2.status =
        Status.unauthorized := by
  have hsign : signed cat = none := by
    unfold signed
    simp [h]
  have hcmd := postPublish_unsigned cat i hsign
  have hstep : todo.step (onPath .post publishPath (i, ()) ByteArray.empty) cat =
      jsonPublish (i, ()) (onPath .post publishPath (i, ()) ByteArray.empty) cat := by
    rw [step_run (onPath .post publishPath (i, ()) ByteArray.empty) cat,
      serve_post_publish_on i cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonPublish
    simp [hcmd]
  · rw [hstep]
    unfold jsonPublish jsonVerdict verdictStatus
    simp [hcmd, jsonResponse]

theorem publish_miss (name : String) (i : Nat) (cat : Catalog)
    (hs : readSession cat = [name]) (hf : foundPrivate name i (readPrivate cat) = none) :
    (todo.step (onPath .post publishPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .post publishPath (i, ()) ByteArray.empty) cat).2.status =
        Status.notFound := by
  have hsign : signed cat = some name := by
    unfold signed
    simp [hs]
  have hcmd := postPublish_miss cat name i hsign hf
  have hstep : todo.step (onPath .post publishPath (i, ()) ByteArray.empty) cat =
      jsonPublish (i, ()) (onPath .post publishPath (i, ()) ByteArray.empty) cat := by
    rw [step_run (onPath .post publishPath (i, ()) ByteArray.empty) cat,
      serve_post_publish_on i cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonPublish
    simp [hcmd]
  · rw [hstep]
    unfold jsonPublish jsonVerdict verdictStatus
    simp [hcmd, jsonResponse]

/-- Concealing the only public item stores it as that user's private item 0. -/
theorem conceal_adds (name : String) (t : Task) (cat : Catalog)
    (hs : readSession cat = [name]) (h : readTodos cat = some [(0, t)])
    (hp : readPrivate cat = []) (htag : readTags cat = []) :
    readTodos (todo.step (onPath .put concealPath (0, ()) ByteArray.empty) cat).1 = some [] ∧
    readPrivate (todo.step (onPath .put concealPath (0, ()) ByteArray.empty) cat).1 =
      [(0, (name, t))] ∧
    readTags (todo.step (onPath .put concealPath (0, ()) ByteArray.empty) cat).1 = [] ∧
    (todo.step (onPath .put concealPath (0, ()) ByteArray.empty) cat).2.status = Status.ok ∧
    (todo.step (onPath .put concealPath (0, ()) ByteArray.empty) cat).2.body =
      (Json.render (rowsJson [(0, t)] [])).toByteArray := by
  have hsign : signed cat = some name := by
    unfold signed
    simp [hs]
  have hi : indexed [(0, t)] := by
    rw [indexed_iff]
    simp
  have hf := foundItem_some [(0, t)] hi 0 (by simp)
  have hcmd := postConceal_accept cat name 0 t [(0, t)] hsign h hf
  have hstep : todo.step (onPath .put concealPath (0, ()) ByteArray.empty) cat =
      jsonConceal (0, ()) (onPath .put concealPath (0, ()) ByteArray.empty) cat := by
    rw [step_run (onPath .put concealPath (0, ()) ByteArray.empty) cat,
      serve_put_conceal_on 0 cat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]
    unfold jsonConceal
    simp [hcmd, conceal_public_one cat name t h]
  · rw [hstep]
    unfold jsonConceal
    simp [hcmd, conceal_private_one cat name t h hp]
  · rw [hstep]
    unfold jsonConceal
    simp [hcmd, readTags_concealPublic cat [(0, t)] name 0 h, htag,
      deletedTags_nil 0 [(0, t)] hi (by simp)]
  · rw [hstep]
    unfold jsonConceal jsonVerdict verdictStatus
    simp [hcmd, jsonResponse]
  · rw [hstep]
    unfold jsonConceal jsonVerdict verdictStatus privateRows signed
    simp [hcmd, jsonResponse, readSession_concealPublic, hs,
      conceal_private_one cat name t h hp, mine_one]

/-- No session leaves the catalog and answers 401. -/
theorem conceal_unsigned (i : Nat) (cat : Catalog) (h : readSession cat = []) :
    (todo.step (onPath .put concealPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .put concealPath (i, ()) ByteArray.empty) cat).2.status =
        Status.unauthorized := by
  have hsign : signed cat = none := by
    unfold signed
    simp [h]
  have hcmd := postConceal_unsigned cat i hsign
  have hstep : todo.step (onPath .put concealPath (i, ()) ByteArray.empty) cat =
      jsonConceal (i, ()) (onPath .put concealPath (i, ()) ByteArray.empty) cat := by
    rw [step_run (onPath .put concealPath (i, ()) ByteArray.empty) cat,
      serve_put_conceal_on i cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonConceal
    simp [hcmd]
  · rw [hstep]
    unfold jsonConceal jsonVerdict verdictStatus
    simp [hcmd, jsonResponse]

theorem conceal_miss (name : String) (i : Nat) (cat : Catalog) (rows : List (Nat × Task))
    (hs : readSession cat = [name]) (h : readTodos cat = some rows) (hi : indexed rows)
    (hf : foundItem i rows = none) :
    (todo.step (onPath .put concealPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .put concealPath (i, ()) ByteArray.empty) cat).2.status =
        Status.notFound := by
  have hsign : signed cat = some name := by
    unfold signed
    simp [hs]
  have hcmd := postConceal_miss cat name i rows hsign h hi hf
  have hstep : todo.step (onPath .put concealPath (i, ()) ByteArray.empty) cat =
      jsonConceal (i, ()) (onPath .put concealPath (i, ()) ByteArray.empty) cat := by
    rw [step_run (onPath .put concealPath (i, ()) ByteArray.empty) cat,
      serve_put_conceal_on i cat]
  refine ⟨?_, ?_⟩
  · rw [hstep]
    unfold jsonConceal
    simp [hcmd]
  · rw [hstep]
    unfold jsonConceal jsonVerdict verdictStatus
    simp [hcmd, jsonResponse]

/-- A request does not delete `i`, mark `i` done, or conceal `i`.
Conceal is `PUT /api/todos/<i>/private`. -/
def leaves (req : Request) (i : Nat) : Prop :=
  (req.method ≠ .delete ∨
    ((∀ j, matchSegs todoItemPath (splitAbs req.target.path) = some (j, ()) → j ≠ i) ∧
      (∀ j, matchSegs apiItemPath (splitAbs req.target.path) = some (j, ()) → j ≠ i))) ∧
  (req.method ≠ .put ∨
    ((∀ j, matchSegs todoItemPath (splitAbs req.target.path) = some (j, ()) → j ≠ i) ∧
      (∀ j, matchSegs apiItemPath (splitAbs req.target.path) = some (j, ()) → j ≠ i) ∧
      (∀ j, matchSegs concealPath (splitAbs req.target.path) = some (j, ()) → j ≠ i)))

theorem serve_keeps_open (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (title : String) (h : readTodos cat = some rows) (hk : keyed rows)
    (hp : (i, { title := title, done := false }) ∈ rows) (hs : leaves req i) :
    ∃ rows', readTodos (serve req cat).1 = some rows' ∧
      (i, { title := title, done := false }) ∈ rows' := by
  refine serve_by_verb
      (P := fun xs => (i, { title := title, done := false }) ∈ xs) req cat rows h
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; exact hp
  · intro _; exact hp
  · exact fun _ _ =>
      holds_decode (fun xs => (i, { title := title, done := false }) ∈ xs) rows
        (postedRows rows) (String.fromUTF8? req.body) hp (fun added => by
          unfold postedRows addQuery
          exact Crud.mem_create rows hk { title := added, done := false } hp)
  · exact fun _ _ =>
      holds_decode (fun xs => (i, { title := title, done := false }) ∈ xs) rows
        (postedRows rows) (req.readJson >>= titleOf) hp (fun added => by
          unfold postedRows addQuery
          exact Crud.mem_create rows hk { title := added, done := false } hp)
  · intro _ _; exact hp
  · intro j hm hpath
    have hne : j ≠ i := by
      cases hs.2 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.1 j hpath
    rw [markedRows_keyed rows hk j]
    exact mem_map_fixed rows (markAt j) (i, { title := title, done := false }) hp
      (markAt_skip j (i, { title := title, done := false }) (Or.inl (Ne.symm hne)))
  · intro j hm hpath
    have hne : j ≠ i := by
      cases hs.2 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.2.1 j hpath
    rw [markedRows_keyed rows hk j]
    exact mem_map_fixed rows (markAt j) (i, { title := title, done := false }) hp
      (markAt_skip j (i, { title := title, done := false }) (Or.inl (Ne.symm hne)))
  · intro _ _; exact hp
  · intro j hm hpath
    have hne : j ≠ i := by
      cases hs.1 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.1 j hpath
    unfold deletedRows dropQuery
    exact Crud.mem_delete_ne rows hk j hp (Ne.symm hne)
  · intro j hm hpath
    have hne : j ≠ i := by
      cases hs.1 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.2 j hpath
    unfold deletedRows dropQuery
    exact Crud.mem_delete_ne rows hk j hp (Ne.symm hne)
  · intro _ _; exact hp
  · intro j _ _
    cases hsign : signed cat with
    | none => simpa [hsign] using hp
    | some name =>
      cases hf : foundPrivate name j (readPrivate cat) with
      | none =>
        have hrows : publishedRows rows (readPrivate cat) name j = rows :=
          publishedRows_miss rows (readPrivate cat) name j
            (keyed_nodup rows hk) (readPrivate_nodup cat) hf
        simpa [hsign, hrows] using hp
      | some t =>
        have hrows : publishedRows rows (readPrivate cat) name j =
            rows ++ [(freshKey rows, t)] :=
          publishedRows_hit_keyed rows (readPrivate cat) name j t hk
            (readPrivate_nodup cat) hf
        simp only [hrows]
        exact List.mem_append_left _ hp
  · intro j hm hpath
    cases hsign : signed cat with
    | none => simpa [hsign] using hp
    | some _ =>
      have hne : j ≠ i := by
        cases hs.2 with
        | inl hmeth => exact absurd hm hmeth
        | inr hall => exact hall.2.2 j hpath
      have hmem : (i, { title := title, done := false }) ∈ deletedRows j rows := by
        unfold deletedRows dropQuery
        exact Crud.mem_delete_ne rows hk j hp (Ne.symm hne)
      simpa [hsign] using hmem

theorem step_keeps_open (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (title : String) (h : readTodos cat = some rows) (hk : keyed rows)
    (hp : (i, { title := title, done := false }) ∈ rows) (hs : leaves req i) :
    ∃ rows', readTodos (todo.step req cat).1 = some rows' ∧ keyed rows' ∧
      (i, { title := title, done := false }) ∈ rows' := by
  obtain ⟨rows1, h1, hk1⟩ := serve_keyed req cat rows h hk
  obtain ⟨rows2, h2, hp2⟩ := serve_keeps_open req cat rows i title h hk hp hs
  have hEq : some rows1 = some rows2 := by rw [← h1, h2]
  injection hEq with hsame
  subst hsame
  exact ⟨rows1, by rw [step_run req cat]; exact h1, hk1, hp2⟩

theorem posted_sticks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (title : String)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (hp : (i, { title := title, done := false }) ∈ rows)
    (reqs : List Request) (hs : ∀ req ∈ reqs, leaves req i) :
    ∃ rows', readTodos (run todo cat reqs).1 = some rows' ∧ keyed rows' ∧
      (i, { title := title, done := false }) ∈ rows' := by
  induction reqs generalizing cat rows with
  | nil =>
    exact ⟨rows, by simpa [run] using h, hk, hp⟩
  | cons req reqs ih =>
    obtain ⟨rows1, h1, hk1, hp1⟩ :=
      step_keeps_open req cat rows i title h hk hp (hs req List.mem_cons_self)
    have htail := ih (todo.step req cat).1 rows1 h1 hk1 hp1
      (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    simpa [run] using htail

theorem get_open (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (t : Task)
    (h : readTodos cat = some rows) (hk : keyed rows) (hm : (i, t) ∈ rows) :
    (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat).2 =
        htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat))) ∧
      (todo.step (onPath .get apiItemPath (i, ()) ByteArray.empty) cat).2 =
        jsonResponse Status.ok [] (rowJson (i, t) (tagsFor i (readTags cat))) := by
  have hf := foundItem_keyed rows hk i t hm
  have hs : serve (onPath .get todoItemPath (i, ()) ByteArray.empty) cat =
      (cat, htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat)))) := by
    rw [serve_get_item_on i cat]
    unfold itemGet storedTodos
    simp [h, hf]
  have hstep := step_static (onPath .get todoItemPath (i, ()) ByteArray.empty) cat rows
    (htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat)))) h hs
  have hsj : serve (onPath .get apiItemPath (i, ()) ByteArray.empty) cat =
      (cat, jsonResponse Status.ok [] (rowJson (i, t) (tagsFor i (readTags cat)))) := by
    rw [serve_get_api_item_on i cat]
    unfold jsonItemGet storedTodos
    simp [h, hf]
  have hstepj := step_static (onPath .get apiItemPath (i, ()) ByteArray.empty) cat rows
    (jsonResponse Status.ok [] (rowJson (i, t) (tagsFor i (readTags cat)))) h hsj
  refine ⟨by rw [hstep], by rw [hstep], by rw [hstepj]⟩

theorem posted_get (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hk : keyed rows) (i : Nat)
    (hpost : readTodos (todo.step (onPath .post todoListPath () title.toByteArray) cat).1 =
        some (rows ++ [(i, { title := title, done := false })]))
    (reqs : List Request) (hs : ∀ req ∈ reqs, leaves req i) :
    let cat' :=
      (run todo (todo.step (onPath .post todoListPath () title.toByteArray) cat).1 reqs).1
    ∃ rows',
      readTodos cat' = some rows' ∧
      keyed rows' ∧
      (i, { title := title, done := false }) ∈ rows' ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat').1 = cat' ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat').2 =
        htmlResponse Status.ok []
          (onePage { title := title, done := false } (tagsFor i (readTags cat'))) ∧
      (todo.step (onPath .get apiItemPath (i, ()) ByteArray.empty) cat').2 =
        jsonResponse Status.ok []
          (rowJson (i, { title := title, done := false }) (tagsFor i (readTags cat'))) := by
  intro cat'
  let postReq := onPath .post todoListPath () title.toByteArray
  obtain ⟨rows1, hserve, hk1⟩ := serve_keyed postReq cat rows h hk
  have hboth : some (rows ++ [(i, { title := title, done := false })]) = some rows1 := by
    simp only [postReq] at hserve ⊢
    rw [← hpost, step_read postReq cat rows h, hserve]
  injection hboth with heq
  subst heq
  have hp : (i, { title := title, done := false }) ∈
      rows ++ [(i, { title := title, done := false })] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨rows', hrows, hk', hmem⟩ :=
    posted_sticks (todo.step postReq cat).1
      (rows ++ [(i, { title := title, done := false })]) i title
      (by simp only [postReq]; exact hpost) hk1 hp reqs hs
  have hrows' : readTodos cat' = some rows' := by
    simpa [cat', postReq] using hrows
  have hget := get_open cat' rows' i { title := title, done := false } hrows' hk' hmem
  exact ⟨rows', hrows', hk', hmem, hget.1, hget.2.1, hget.2.2⟩

theorem serve_keeps_title (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (title : String) (h : readTodos cat = some rows) (hk : keyed rows)
    (ht : ∃ t, (i, t) ∈ rows ∧ t.title = title) (hs : spares req i) :
    ∃ rows', readTodos (serve req cat).1 = some rows' ∧
      ∃ t, (i, t) ∈ rows' ∧ t.title = title := by
  refine serve_by_verb
      (P := fun xs => ∃ t, (i, t) ∈ xs ∧ t.title = title) req cat rows h
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; exact ht
  · intro _; exact ht
  · exact fun _ _ =>
      holds_decode (fun xs => ∃ t, (i, t) ∈ xs ∧ t.title = title) rows
        (postedRows rows) (String.fromUTF8? req.body) ht (fun added => by
          unfold postedRows addQuery
          exact Crud.atKey_create i (fun t : Task => t.title = title) rows hk
            { title := added, done := false } ht)
  · exact fun _ _ =>
      holds_decode (fun xs => ∃ t, (i, t) ∈ xs ∧ t.title = title) rows
        (postedRows rows) (req.readJson >>= titleOf) ht (fun added => by
          unfold postedRows addQuery
          exact Crud.atKey_create i (fun t : Task => t.title = title) rows hk
            { title := added, done := false } ht)
  · intro _ _; exact ht
  · intro j _ _
    rw [markedRows_keyed rows hk j]
    obtain ⟨t, hmem, hsame⟩ := ht
    exact atKey_map_keep i (fun u : Task => u.title = title) rows (markAt j)
      ⟨t, hmem, fst_markAt j (i, t), by rw [markAt_title j (i, t)]; exact hsame⟩
  · intro j _ _
    rw [markedRows_keyed rows hk j]
    obtain ⟨t, hmem, hsame⟩ := ht
    exact atKey_map_keep i (fun u : Task => u.title = title) rows (markAt j)
      ⟨t, hmem, fst_markAt j (i, t), by rw [markAt_title j (i, t)]; exact hsame⟩
  · intro _ _; exact ht
  · intro j hm hpath
    have hne : j ≠ i := by
      cases hs.1 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.1 j hpath
    unfold deletedRows dropQuery
    exact Crud.atKey_delete i j (fun t : Task => t.title = title) rows hk (Ne.symm hne) ht
  · intro j hm hpath
    have hne : j ≠ i := by
      cases hs.1 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.2 j hpath
    unfold deletedRows dropQuery
    exact Crud.atKey_delete i j (fun t : Task => t.title = title) rows hk (Ne.symm hne) ht
  · intro _ _; exact ht
  · intro j _ _
    cases hsign : signed cat with
    | none =>
      exact ht
    | some name =>
      cases hf : foundPrivate name j (readPrivate cat) with
      | none =>
        have hrows : publishedRows rows (readPrivate cat) name j = rows :=
          publishedRows_miss rows (readPrivate cat) name j
            (keyed_nodup rows hk) (readPrivate_nodup cat) hf
        simp only [hrows]
        exact ht
      | some task =>
        have hrows : publishedRows rows (readPrivate cat) name j =
            rows ++ [(freshKey rows, task)] :=
          publishedRows_hit_keyed rows (readPrivate cat) name j task hk
            (readPrivate_nodup cat) hf
        simp only [hrows]
        exact atKey_append i (fun u : Task => u.title = title) rows (freshKey rows, task) ht
  · intro j hm hpath
    cases hsign : signed cat with
    | none =>
      exact ht
    | some _ =>
      have hne : j ≠ i := by
        cases hs.2 with
        | inl hmeth => exact absurd hm hmeth
        | inr hall => exact hall j hpath
      have hkeep : ∃ t, (i, t) ∈ deletedRows j rows ∧ t.title = title := by
        unfold deletedRows dropQuery
        exact Crud.atKey_delete i j (fun t : Task => t.title = title) rows hk (Ne.symm hne) ht
      simpa [hsign] using hkeep

theorem step_keeps_title (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (title : String) (h : readTodos cat = some rows) (hk : keyed rows)
    (ht : ∃ t, (i, t) ∈ rows ∧ t.title = title) (hs : spares req i) :
    ∃ rows', readTodos (todo.step req cat).1 = some rows' ∧ keyed rows' ∧
      ∃ t, (i, t) ∈ rows' ∧ t.title = title := by
  obtain ⟨rows1, h1, hk1⟩ := serve_keyed req cat rows h hk
  obtain ⟨rows2, h2, ht2⟩ := serve_keeps_title req cat rows i title h hk ht hs
  have hEq : some rows1 = some rows2 := by rw [← h1, h2]
  injection hEq with hsame
  subst hsame
  exact ⟨rows1, by rw [step_run req cat]; exact h1, hk1, ht2⟩

theorem title_sticks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (title : String)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (ht : ∃ t, (i, t) ∈ rows ∧ t.title = title)
    (reqs : List Request) (hs : ∀ req ∈ reqs, spares req i) :
    ∃ rows', readTodos (run todo cat reqs).1 = some rows' ∧ keyed rows' ∧
      ∃ t, (i, t) ∈ rows' ∧ t.title = title := by
  induction reqs generalizing cat rows with
  | nil =>
    exact ⟨rows, by simpa [run] using h, hk, ht⟩
  | cons req reqs ih =>
    obtain ⟨rows1, h1, hk1, ht1⟩ :=
      step_keeps_title req cat rows i title h hk ht (hs req List.mem_cons_self)
    have htail := ih (todo.step req cat).1 rows1 h1 hk1 ht1
      (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    simpa [run] using htail

/-- The list page and both item reads show the task stored at `i`. -/
theorem get_titled (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (title : String)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (ht : ∃ t, (i, t) ∈ rows ∧ t.title = title) :
    ∃ t, (i, t) ∈ rows ∧ t.title = title ∧
      (todo.step (onPath .get todoListPath () ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get todoListPath () ByteArray.empty) cat).2 =
        htmlResponse Status.ok [] (viewPage rows (readTags cat)) ∧
      HasText (viewPage rows (readTags cat)) title ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat).2 =
        htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat))) ∧
      (todo.step (onPath .get apiItemPath (i, ()) ByteArray.empty) cat).2 =
        jsonResponse Status.ok [] (rowJson (i, t) (tagsFor i (readTags cat))) := by
  obtain ⟨t, hmem, hsame⟩ := ht
  have hpage := get_page cat rows h
  have htext := view_hasText rows (readTags cat) (i, t) hmem
  rw [hsame] at htext
  have hget := get_open cat rows i t h hk hmem
  exact ⟨t, hmem, hsame, hpage.1, hpage.2, htext, hget.1, hget.2.1, hget.2.2⟩

/-- After `POST`, a trace that may mark `i` done still shows `title` on the list
and on both item reads. `spares` still excludes deleting or concealing `i`. -/
theorem posted_title (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hk : keyed rows) (i : Nat)
    (hpost : readTodos (todo.step (onPath .post todoListPath () title.toByteArray) cat).1 =
        some (rows ++ [(i, { title := title, done := false })]))
    (reqs : List Request) (hs : ∀ req ∈ reqs, spares req i) :
    let cat' :=
      (run todo (todo.step (onPath .post todoListPath () title.toByteArray) cat).1 reqs).1
    ∃ rows', ∃ t,
      readTodos cat' = some rows' ∧
      keyed rows' ∧
      (i, t) ∈ rows' ∧
      t.title = title ∧
      (todo.step (onPath .get todoListPath () ByteArray.empty) cat').1 = cat' ∧
      (todo.step (onPath .get todoListPath () ByteArray.empty) cat').2 =
        htmlResponse Status.ok [] (viewPage rows' (readTags cat')) ∧
      HasText (viewPage rows' (readTags cat')) title ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat').1 = cat' ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat').2 =
        htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat'))) ∧
      (todo.step (onPath .get apiItemPath (i, ()) ByteArray.empty) cat').2 =
        jsonResponse Status.ok [] (rowJson (i, t) (tagsFor i (readTags cat'))) := by
  intro cat'
  let postReq := onPath .post todoListPath () title.toByteArray
  obtain ⟨rows1, hserve, hk1⟩ := serve_keyed postReq cat rows h hk
  have hboth : some (rows ++ [(i, { title := title, done := false })]) = some rows1 := by
    simp only [postReq] at hserve ⊢
    rw [← hpost, step_read postReq cat rows h, hserve]
  injection hboth with heq
  subst heq
  have ht : ∃ t, (i, t) ∈ rows ++ [(i, { title := title, done := false })] ∧
      t.title = title :=
    ⟨{ title := title, done := false },
      List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  obtain ⟨rows', hrows, hk', ht'⟩ :=
    title_sticks (todo.step postReq cat).1
      (rows ++ [(i, { title := title, done := false })]) i title
      (by simp only [postReq]; exact hpost) hk1 ht reqs hs
  have hrows' : readTodos cat' = some rows' := by
    simpa [cat', postReq] using hrows
  obtain ⟨t, hmem, hsame, hlist1, hlist2, htext, hitem1, hitem2, hapi⟩ :=
    get_titled cat' rows' i title hrows' hk' ht'
  exact ⟨rows', t, hrows', hk', hmem, hsame, hlist1, hlist2, htext, hitem1, hitem2, hapi⟩

theorem serve_keeps_done_row (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (title : String) (h : readTodos cat = some rows) (hk : keyed rows)
    (hp : (i, { title := title, done := true }) ∈ rows) (hs : spares req i) :
    ∃ rows', readTodos (serve req cat).1 = some rows' ∧
      (i, { title := title, done := true }) ∈ rows' := by
  refine serve_by_verb
      (P := fun xs => (i, { title := title, done := true }) ∈ xs) req cat rows h
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; exact hp
  · intro _; exact hp
  · exact fun _ _ =>
      holds_decode
        (fun xs => (i, { title := title, done := true }) ∈ xs) rows
        (postedRows rows) (String.fromUTF8? req.body) hp (fun added => by
          unfold postedRows addQuery
          exact Crud.mem_create rows hk { title := added, done := false } hp)
  · exact fun _ _ =>
      holds_decode
        (fun xs => (i, { title := title, done := true }) ∈ xs) rows
        (postedRows rows) (req.readJson >>= titleOf) hp (fun added => by
          unfold postedRows addQuery
          exact Crud.mem_create rows hk { title := added, done := false } hp)
  · intro _ _; exact hp
  · intro j _ _
    rw [markedRows_keyed rows hk j]
    exact mem_map_fixed rows (markAt j) (i, { title := title, done := true }) hp
      (markAt_skip j (i, { title := title, done := true }) (Or.inr rfl))
  · intro j _ _
    rw [markedRows_keyed rows hk j]
    exact mem_map_fixed rows (markAt j) (i, { title := title, done := true }) hp
      (markAt_skip j (i, { title := title, done := true }) (Or.inr rfl))
  · intro _ _; exact hp
  · intro j hm hpath
    have hne : j ≠ i := by
      cases hs.1 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.1 j hpath
    unfold deletedRows dropQuery
    exact Crud.mem_delete_ne rows hk j hp (Ne.symm hne)
  · intro j hm hpath
    have hne : j ≠ i := by
      cases hs.1 with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.2 j hpath
    unfold deletedRows dropQuery
    exact Crud.mem_delete_ne rows hk j hp (Ne.symm hne)
  · intro _ _; exact hp
  · intro j _ _
    cases hsign : signed cat with
    | none =>
      exact hp
    | some name =>
      cases hf : foundPrivate name j (readPrivate cat) with
      | none =>
        have hrows : publishedRows rows (readPrivate cat) name j = rows :=
          publishedRows_miss rows (readPrivate cat) name j
            (keyed_nodup rows hk) (readPrivate_nodup cat) hf
        simp only [hrows]
        exact hp
      | some task =>
        have hrows : publishedRows rows (readPrivate cat) name j =
            rows ++ [(freshKey rows, task)] :=
          publishedRows_hit_keyed rows (readPrivate cat) name j task hk
            (readPrivate_nodup cat) hf
        simp only [hrows]
        exact List.mem_append_left _ hp
  · intro j hm hpath
    cases hsign : signed cat with
    | none =>
      exact hp
    | some _ =>
      have hne : j ≠ i := by
        cases hs.2 with
        | inl hmeth => exact absurd hm hmeth
        | inr hall => exact hall j hpath
      have hmem : (i, { title := title, done := true }) ∈ deletedRows j rows := by
        unfold deletedRows dropQuery
        exact Crud.mem_delete_ne rows hk j hp (Ne.symm hne)
      simpa [hsign] using hmem

theorem step_keeps_done_row (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (title : String) (h : readTodos cat = some rows) (hk : keyed rows)
    (hp : (i, { title := title, done := true }) ∈ rows) (hs : spares req i) :
    ∃ rows', readTodos (todo.step req cat).1 = some rows' ∧ keyed rows' ∧
      (i, { title := title, done := true }) ∈ rows' := by
  obtain ⟨rows1, h1, hk1⟩ := serve_keyed req cat rows h hk
  obtain ⟨rows2, h2, hp2⟩ := serve_keeps_done_row req cat rows i title h hk hp hs
  have hEq : some rows1 = some rows2 := by rw [← h1, h2]
  injection hEq with hsame
  subst hsame
  exact ⟨rows1, by rw [step_run req cat]; exact h1, hk1, hp2⟩

theorem done_row_sticks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (title : String)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (hp : (i, { title := title, done := true }) ∈ rows)
    (reqs : List Request) (hs : ∀ req ∈ reqs, spares req i) :
    ∃ rows', readTodos (run todo cat reqs).1 = some rows' ∧ keyed rows' ∧
      (i, { title := title, done := true }) ∈ rows' := by
  induction reqs generalizing cat rows with
  | nil =>
    exact ⟨rows, by simpa [run] using h, hk, hp⟩
  | cons req reqs ih =>
    obtain ⟨rows1, h1, hk1, hp1⟩ :=
      step_keeps_done_row req cat rows i title h hk hp (hs req List.mem_cons_self)
    have htail := ih (todo.step req cat).1 rows1 h1 hk1 hp1
      (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    simpa [run] using htail

/-- `PUT /todos/<i>` turns the open row into the done row with the same title. -/
theorem mark_opens (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hk : keyed rows) (i : Nat)
    (hp : (i, { title := title, done := false }) ∈ rows) :
    ∃ rows', readTodos (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 =
        some rows' ∧ keyed rows' ∧
      (i, { title := title, done := true }) ∈ rows' := by
  have hrows : readTodos (serve (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 =
      some (rows.map (markAt i)) := by
    rw [serve_put_item_on i cat, markDone_fst, read_markTodo cat rows i h,
      markedRows_keyed rows hk i]
  exact ⟨rows.map (markAt i),
    by rw [step_read (onPath .put todoItemPath (i, ()) ByteArray.empty) cat rows h]; exact hrows,
    keyed_map_fst rows hk (markAt i) (fun p => fst_markAt i p),
    marked_open_mem rows i title hp⟩

/-- After marking the posted row done, a `spares` trace still returns that done row. -/
theorem marked_get (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hk : keyed rows) (i : Nat)
    (hp : (i, { title := title, done := false }) ∈ rows)
    (reqs : List Request) (hs : ∀ req ∈ reqs, spares req i) :
    let cat' :=
      (run todo (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1 reqs).1
    ∃ rows',
      readTodos cat' = some rows' ∧
      keyed rows' ∧
      (i, { title := title, done := true }) ∈ rows' ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat').1 = cat' ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat').2 =
        htmlResponse Status.ok []
          (onePage { title := title, done := true } (tagsFor i (readTags cat'))) ∧
      (todo.step (onPath .get apiItemPath (i, ()) ByteArray.empty) cat').2 =
        jsonResponse Status.ok []
          (rowJson (i, { title := title, done := true }) (tagsFor i (readTags cat'))) := by
  intro cat'
  let putReq := onPath .put todoItemPath (i, ()) ByteArray.empty
  obtain ⟨rows0, h0, hk0, hp0⟩ := mark_opens title cat rows h hk i hp
  obtain ⟨rows', hrows, hk', hmem⟩ :=
    done_row_sticks (todo.step putReq cat).1 rows0 i title h0 hk0 hp0 reqs hs
  have hrows' : readTodos cat' = some rows' := by
    simpa [cat', putReq] using hrows
  have hget := get_open cat' rows' i { title := title, done := true } hrows' hk' hmem
  exact ⟨rows', hrows', hk', hmem, hget.1, hget.2.1, hget.2.2⟩

/-- A request adds no public row. A later `POST` or publish can store a previously
deleted id again, so a missing id stays missing only for requests that do not append. -/
def noAppend (req : Request) : Prop :=
  req.method ≠ .post ∨
    ((matchSegs todoListPath (splitAbs req.target.path) = some () →
        String.fromUTF8? req.body = none) ∧
      (matchSegs apiListPath (splitAbs req.target.path) = some () →
        (req.readJson >>= titleOf) = none) ∧
      matchSegs publishPath (splitAbs req.target.path) = none)

theorem serve_keeps_absent (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) (hk : keyed rows)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i) (hs : noAppend req) :
    ∃ rows', readTodos (serve req cat).1 = some rows' ∧ ∀ p ∈ rows', p.1 ≠ i := by
  refine serve_by_verb
      (P := fun xs => ∀ p ∈ xs, p.1 ≠ i) req cat rows h
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; exact hmiss
  · intro _; exact hmiss
  · intro hm hp
    cases hutf : String.fromUTF8? req.body with
    | none =>
      exact hmiss
    | some _ =>
      have hnone : String.fromUTF8? req.body = none := by
        cases hs with
        | inl hmeth => exact absurd hm hmeth
        | inr hall => exact hall.1 hp
      cases hutf.symm.trans hnone
  · intro hm hp
    cases hdec : req.readJson >>= titleOf with
    | none =>
      exact hmiss
    | some _ =>
      have hnone : (req.readJson >>= titleOf) = none := by
        cases hs with
        | inl hmeth => exact absurd hm hmeth
        | inr hall => exact hall.2.1 hp
      cases hdec.symm.trans hnone
  · intro _ _; exact hmiss
  · intro j _ _
    rw [markedRows_keyed rows hk j]
    intro p hp
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hp
    have hkey : p.1 = q.1 := by
      rw [← heq]
      exact fst_markAt j q
    rw [hkey]
    exact hmiss q hq
  · intro j _ _
    rw [markedRows_keyed rows hk j]
    intro p hp
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hp
    have hkey : p.1 = q.1 := by
      rw [← heq]
      exact fst_markAt j q
    rw [hkey]
    exact hmiss q hq
  · intro _ _; exact hmiss
  · intro j _ _
    rw [deletedRows_eq j rows hk]
    intro p hp
    exact hmiss p (List.mem_filter.mp hp).1
  · intro j _ _
    rw [deletedRows_eq j rows hk]
    intro p hp
    exact hmiss p (List.mem_filter.mp hp).1
  · intro _ _; exact hmiss
  · intro j hm hp
    have hnone : matchSegs publishPath (splitAbs req.target.path) = none := by
      cases hs with
      | inl hmeth => exact absurd hm hmeth
      | inr hall => exact hall.2.2
    cases hp.symm.trans hnone
  · intro j _ _
    cases hsign : signed cat with
    | none =>
      exact hmiss
    | some _ =>
      have hdel : deletedRows j rows = rows.filter (fun p => !(p.1 == j)) :=
        deletedRows_eq j rows hk
      have hsub : ∀ p ∈ rows.filter (fun p => !(p.1 == j)), p.1 ≠ i := by
        intro p hp
        exact hmiss p (List.mem_filter.mp hp).1
      simp only [hdel]
      exact hsub

theorem step_keeps_absent (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (h : readTodos cat = some rows) (hk : keyed rows)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i) (hs : noAppend req) :
    ∃ rows', readTodos (todo.step req cat).1 = some rows' ∧ keyed rows' ∧
      ∀ p ∈ rows', p.1 ≠ i := by
  obtain ⟨rows1, h1, hk1⟩ := serve_keyed req cat rows h hk
  obtain ⟨rows2, h2, hmiss2⟩ := serve_keeps_absent req cat rows i h hk hmiss hs
  have hEq : some rows1 = some rows2 := by rw [← h1, h2]
  injection hEq with hsame
  subst hsame
  exact ⟨rows1, by rw [step_run req cat]; exact h1, hk1, hmiss2⟩

theorem absent_sticks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i)
    (reqs : List Request) (hs : ∀ req ∈ reqs, noAppend req) :
    ∃ rows', readTodos (run todo cat reqs).1 = some rows' ∧ keyed rows' ∧
      ∀ p ∈ rows', p.1 ≠ i := by
  induction reqs generalizing cat rows with
  | nil =>
    exact ⟨rows, by simpa [run] using h, hk, hmiss⟩
  | cons req reqs ih =>
    obtain ⟨rows1, h1, hk1, hmiss1⟩ :=
      step_keeps_absent req cat rows i h hk hmiss (hs req List.mem_cons_self)
    have htail := ih (todo.step req cat).1 rows1 h1 hk1 hmiss1
      (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    simpa [run] using htail

theorem delete_drops (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hk : keyed rows) :
    ∃ rows', readTodos (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1 =
        some rows' ∧ keyed rows' ∧ ∀ p ∈ rows', p.1 ≠ i := by
  refine ⟨deletedRows i rows, ?_, deletedRows_keyed i rows hk,
    deletedRows_key_absent i rows (keyed_nodup rows hk)⟩
  rw [step_run (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat,
    serve_delete_item_on i cat]
  unfold itemDelete
  rw [deleteItem_fst, read_deleteTodo cat rows i h]

/-- Both item reads are 404 when `i` is not a stored key. -/
theorem get_absent (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i) :
    (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat).2 =
        htmlResponse Status.notFound [] (todoPage (tasksOf rows)) ∧
      (todo.step (onPath .get apiItemPath (i, ()) ByteArray.empty) cat).2 =
        jsonResponse Status.notFound [] (errorJson "not found") := by
  have hf := foundItem_absent rows hk i hmiss
  have hs : serve (onPath .get todoItemPath (i, ()) ByteArray.empty) cat =
      (cat, htmlResponse Status.notFound [] (todoPage (tasksOf rows))) := by
    rw [serve_get_item_on i cat]
    unfold itemGet storedTodos
    simp [h, hf]
  have hstep := step_static (onPath .get todoItemPath (i, ()) ByteArray.empty) cat rows
    (htmlResponse Status.notFound [] (todoPage (tasksOf rows))) h hs
  have hsj : serve (onPath .get apiItemPath (i, ()) ByteArray.empty) cat =
      (cat, jsonResponse Status.notFound [] (errorJson "not found")) := by
    rw [serve_get_api_item_on i cat]
    unfold jsonItemGet storedTodos
    simp [h, hf]
  have hstepj := step_static (onPath .get apiItemPath (i, ()) ByteArray.empty) cat rows
    (jsonResponse Status.notFound [] (errorJson "not found")) h hsj
  refine ⟨by rw [hstep], by rw [hstep], by rw [hstepj]⟩

/-- After `DELETE /todos/<i>`, a trace that adds no public row still answers 404
for that id. `GET`, `HEAD`, mark, conceal, tag, and private requests are such a trace. -/
theorem deleted_get (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (reqs : List Request) (hs : ∀ req ∈ reqs, noAppend req) :
    let cat' :=
      (run todo (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1 reqs).1
    ∃ rows',
      readTodos cat' = some rows' ∧
      keyed rows' ∧
      (∀ p ∈ rows', p.1 ≠ i) ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat').1 = cat' ∧
      (todo.step (onPath .get todoItemPath (i, ()) ByteArray.empty) cat').2 =
        htmlResponse Status.notFound [] (todoPage (tasksOf rows')) ∧
      (todo.step (onPath .get apiItemPath (i, ()) ByteArray.empty) cat').2 =
        jsonResponse Status.notFound [] (errorJson "not found") := by
  intro cat'
  let delReq := onPath .delete todoItemPath (i, ()) ByteArray.empty
  obtain ⟨rows0, h0, hk0, hmiss0⟩ := delete_drops cat rows i h hk
  obtain ⟨rows', hrows, hk', hmiss'⟩ :=
    absent_sticks (todo.step delReq cat).1 rows0 i h0 hk0 hmiss0 reqs hs
  have hrows' : readTodos cat' = some rows' := by
    simpa [cat', delReq] using hrows
  have hget := get_absent cat' rows' i hrows' hk' hmiss'
  exact ⟨rows', hrows', hk', hmiss', hget.1, hget.2.1, hget.2.2⟩

/-- A request leaves the tag `(i, name)` stored. It does not delete item `i`,
conceal item `i`, or delete that name from item `i`. -/
def keepsTag (req : Request) (i : Nat) (name : String) : Prop :=
  (req.method ≠ .delete ∨
    ((∀ j, matchSegs todoItemPath (splitAbs req.target.path) = some (j, ()) → j ≠ i) ∧
      (∀ j, matchSegs apiItemPath (splitAbs req.target.path) = some (j, ()) → j ≠ i) ∧
      (∀ j, matchSegs tagPath (splitAbs req.target.path) = some (j, ()) →
        j ≠ i ∨ String.fromUTF8? req.body ≠ some name) ∧
      (∀ j, matchSegs apiTagPath (splitAbs req.target.path) = some (j, ()) →
        j ≠ i ∨ (req.readJson >>= nameOf) ≠ some name))) ∧
  (req.method ≠ .put ∨
    ∀ j, matchSegs concealPath (splitAbs req.target.path) = some (j, ()) → j ≠ i)

theorem keepsTag_spares (req : Request) (i : Nat) (name : String)
    (h : keepsTag req i name) : spares req i := by
  refine ⟨?_, h.2⟩
  cases h.1 with
  | inl hmeth => exact Or.inl hmeth
  | inr hall => exact Or.inr ⟨hall.1, hall.2.1⟩

theorem serve_keeps_tag (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (name : String) (hread : readTodos cat = some rows)
    (htag : (i, name) ∈ readTags cat) (hs : keepsTag req i name) :
    (i, name) ∈ readTags (serve req cat).1 := by
  cases hm : req.method with
  | get =>
    rw [serve_get_rows req cat (Or.inl hm)]
    exact htag
  | head =>
    rw [serve_get_rows req cat (Or.inr hm)]
    exact htag
  | post =>
    cases hp : matchSegs todoListPath (splitAbs req.target.path) with
    | some u =>
      cases u
      rw [serve_post_list req cat hm hp]
      cases hutf : String.fromUTF8? req.body with
      | none =>
        rw [postStep_none cat req.body hutf]
        exact htag
      | some title =>
        rw [postStep_fst cat title req.body hutf, readTags_postTodos]
        exact htag
    | none =>
      cases ht : matchSegs tagPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk j u =>
          cases u
          rw [serve_post_tag req cat j hm hp ht]
          unfold tagPost
          exact postName_keeps_tag cat rows j i (String.fromUTF8? req.body) name hread htag
      | none =>
        cases ha : matchSegs apiListPath (splitAbs req.target.path) with
        | some u =>
          cases u
          rw [serve_post_api req cat hm hp ht ha]
          cases hdec : req.readJson >>= titleOf with
          | none =>
            rw [jsonListPost_none req cat hdec]
            exact htag
          | some title =>
            rw [jsonListPost_some req cat title hdec, readTags_postTodos]
            exact htag
        | none =>
          cases hg : matchSegs apiTagPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk j u =>
              cases u
              rw [serve_post_api_tag req cat j hm hp ht ha hg]
              unfold jsonTagPost
              exact postName_keeps_tag cat rows j i (req.readJson >>= nameOf) name hread htag
          | none =>
            cases hu : matchSegs userPath (splitAbs req.target.path) with
            | some u =>
              cases u
              rw [serve_post_user req cat hm hp ht ha hg hu]
              unfold jsonSignUp
              rw [openAccount_tags]
              exact htag
            | none =>
              cases hsess : matchSegs sessionPath (splitAbs req.target.path) with
              | some u =>
                cases u
                rw [serve_post_session req cat hm hp ht ha hg hu hsess]
                unfold jsonSignIn
                rw [openSession_tags]
                exact htag
              | none =>
                cases hpv : matchSegs privateListPath (splitAbs req.target.path) with
                | some u =>
                  cases u
                  rw [serve_post_private req cat hm hp ht ha hg hu hsess hpv]
                  unfold jsonPrivatePost
                  rw [postPrivate_tags]
                  exact htag
                | none =>
                  cases hpub : matchSegs publishPath (splitAbs req.target.path) with
                  | some p =>
                    cases p with
                    | mk j u =>
                      cases u
                      rw [serve_post_publish req cat j hm hp ht ha hg hu hsess hpv hpub,
                        jsonPublish_fst]
                      cases hsign : signed cat with
                      | none =>
                        rw [postPublish_unsigned cat j hsign]
                        exact htag
                      | some owner =>
                        rw [postPublish_fst cat owner j hsign, readTags_publishPrivate]
                        exact htag
                  | none =>
                    rw [serve_post_miss req cat hm hp ht ha hg hu hsess hpv hpub]
                    unfold missed
                    exact htag
  | put =>
    cases hp : matchSegs todoItemPath (splitAbs req.target.path) with
    | some p =>
      cases p with
      | mk j u =>
        cases u
        rw [serve_put_item req cat j hm hp, markDone_fst, readTags_markTodo]
        exact htag
    | none =>
      cases ha : matchSegs apiItemPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk j u =>
          cases u
          rw [serve_put_api req cat j hm hp ha, jsonItemPut_fst, readTags_markTodo]
          exact htag
      | none =>
        cases hpi : matchSegs privateItemPath (splitAbs req.target.path) with
        | some p =>
          cases p with
          | mk j u =>
            cases u
            rw [serve_put_private req cat j hm hp ha hpi, jsonPrivatePut_fst, putPrivate_tags]
            exact htag
        | none =>
          cases hcon : matchSegs concealPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk j u =>
              cases u
              rw [serve_put_conceal req cat j hm hp ha hpi hcon, jsonConceal_fst]
              cases hsign : signed cat with
              | none =>
                rw [postConceal_unsigned cat j hsign]
                exact htag
              | some owner =>
                have hne : j ≠ i := by
                  cases hs.2 with
                  | inl hmeth => exact absurd hm hmeth
                  | inr hall => exact hall j hcon
                rw [postConceal_fst cat owner j hsign,
                  readTags_concealPublic cat rows owner j hread]
                exact deletedTags_spares j i name rows (readTags cat) (readTags_nodup cat) hne htag
          | none =>
            rw [serve_put_miss req cat hm hp ha hpi hcon]
            unfold missed
            exact htag
  | delete =>
    cases hp : matchSegs todoItemPath (splitAbs req.target.path) with
    | some p =>
      cases p with
      | mk j u =>
        cases u
        have hne : j ≠ i := by
          cases hs.1 with
          | inl hmeth => exact absurd hm hmeth
          | inr hall => exact hall.1 j hp
        rw [serve_delete_item req cat j hm hp]
        unfold itemDelete
        rw [deleteItem_fst, readTags_deleteTodo cat rows j hread]
        exact deletedTags_spares j i name rows (readTags cat) (readTags_nodup cat) hne htag
    | none =>
      cases ht : matchSegs tagPath (splitAbs req.target.path) with
      | some p =>
        cases p with
        | mk j u =>
          cases u
          rw [serve_delete_tag req cat j hm hp ht]
          unfold tagDelete
          exact dropName_keeps_tag cat rows j i (String.fromUTF8? req.body) name hread htag
            (by
              intro s hsome
              cases hs.1 with
              | inl hmeth => exact absurd hm hmeth
              | inr hall =>
                cases hall.2.2.1 j ht with
                | inl hne => exact Or.inl hne
                | inr hneq =>
                  refine Or.inr ?_
                  intro heq
                  cases heq
                  exact hneq hsome)
      | none =>
        cases ha : matchSegs apiItemPath (splitAbs req.target.path) with
        | some p =>
          cases p with
          | mk j u =>
            cases u
            have hne : j ≠ i := by
              cases hs.1 with
              | inl hmeth => exact absurd hm hmeth
              | inr hall => exact hall.2.1 j ha
            rw [serve_delete_api req cat j hm hp ht ha, jsonItemDelete_fst,
              readTags_deleteTodo cat rows j hread]
            exact deletedTags_spares j i name rows (readTags cat) (readTags_nodup cat) hne htag
        | none =>
          cases hg : matchSegs apiTagPath (splitAbs req.target.path) with
          | some p =>
            cases p with
            | mk j u =>
              cases u
              rw [serve_delete_api_tag req cat j hm hp ht ha hg]
              unfold jsonTagDelete
              exact dropName_keeps_tag cat rows j i (req.readJson >>= nameOf) name hread htag
                (by
                  intro s hsome
                  cases hs.1 with
                  | inl hmeth => exact absurd hm hmeth
                  | inr hall =>
                    cases hall.2.2.2 j hg with
                    | inl hne => exact Or.inl hne
                    | inr hneq =>
                      refine Or.inr ?_
                      intro heq
                      cases heq
                      exact hneq hsome)
          | none =>
            cases hpi : matchSegs privateItemPath (splitAbs req.target.path) with
            | some p =>
              cases p with
              | mk j u =>
                cases u
                rw [serve_delete_private req cat j hm hp ht ha hg hpi]
                unfold jsonPrivateDelete
                rw [dropPrivate_tags]
                exact htag
            | none =>
              rw [serve_delete_miss req cat hm hp ht ha hg hpi]
              unfold missed
              exact htag

theorem step_keeps_tag (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (name : String) (h : readTodos cat = some rows) (hk : keyed rows)
    (htag : (i, name) ∈ readTags cat) (hs : keepsTag req i name) :
    ∃ rows', readTodos (todo.step req cat).1 = some rows' ∧ keyed rows' ∧
      (i, name) ∈ readTags (todo.step req cat).1 := by
  obtain ⟨rows1, h1, hk1⟩ := serve_keyed req cat rows h hk
  have htag1 := serve_keeps_tag req cat rows i name h htag hs
  exact ⟨rows1, by rw [step_run]; exact h1, hk1, by rw [step_run]; exact htag1⟩

theorem tag_sticks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (name : String)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (htag : (i, name) ∈ readTags cat)
    (reqs : List Request) (hs : ∀ req ∈ reqs, keepsTag req i name) :
    ∃ rows', readTodos (run todo cat reqs).1 = some rows' ∧ keyed rows' ∧
      (i, name) ∈ readTags (run todo cat reqs).1 := by
  induction reqs generalizing cat rows with
  | nil =>
    exact ⟨rows, by simpa [run] using h, hk, by simpa [run] using htag⟩
  | cons req reqs ih =>
    obtain ⟨rows1, h1, hk1, htag1⟩ :=
      step_keeps_tag req cat rows i name h hk htag (hs req List.mem_cons_self)
    have htail := ih (todo.step req cat).1 rows1 h1 hk1 htag1
      (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    simpa [run] using htail

/-- `POST /todos/<i>/tags` stores `(i, name)` when `i` is one row and the pair is new. -/
theorem tag_opens (name : String) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (t : Task) (h : readTodos cat = some rows) (hk : keyed rows)
    (hmem : (i, t) ∈ rows) (hfresh : (i, name) ∉ readTags cat) :
    readTodos (todo.step (onPath .post tagPath (i, ()) name.toByteArray) cat).1 = some rows ∧
      readTags (todo.step (onPath .post tagPath (i, ()) name.toByteArray) cat).1 =
        (i, name) :: readTags cat := by
  have hbody : String.fromUTF8? name.toByteArray = some name := utf8_round name
  have hf := foundItem_keyed rows hk i t hmem
  have hitem : foundItem i (storedTodos cat) = some t := by
    simpa [storedTodos, h] using hf
  have hpair := postName_accept cat i name hitem
  have hadded : addedTags i rows (readTags cat) name = (i, name) :: readTags cat :=
    addedTags_fresh i rows (readTags cat) name t hk hmem (readTags_nodup cat) hfresh
  have hcat : (todo.step (onPath .post tagPath (i, ()) name.toByteArray) cat).1 =
      addTag cat i name := by
    rw [step_run (onPath .post tagPath (i, ()) name.toByteArray) cat,
      serve_post_tag_on i name.toByteArray cat]
    unfold tagPost
    rw [onPath_body .post tagPath (i, ()) name.toByteArray, hbody, hpair]
  rw [hcat]
  refine ⟨readTodos_addTag cat rows i name h, ?_⟩
  rw [readTags_addTag cat rows i name h, hadded]

/-- Both tag reads show `name` on the task stored at `i`. -/
theorem get_tagged (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (t : Task) (name : String)
    (h : readTodos cat = some rows) (hk : keyed rows)
    (hmem : (i, t) ∈ rows) (htag : (i, name) ∈ readTags cat) :
    (todo.step (onPath .get tagPath (i, ()) ByteArray.empty) cat).1 = cat ∧
      (todo.step (onPath .get tagPath (i, ()) ByteArray.empty) cat).2 =
        htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat))) ∧
      HasText (onePage t (tagsFor i (readTags cat))) (" #" ++ name) ∧
      (todo.step (onPath .get apiTagPath (i, ()) ByteArray.empty) cat).2 =
        jsonResponse Status.ok [] (tagsJson (tagsFor i (readTags cat))) := by
  have hf := foundItem_keyed rows hk i t hmem
  have htext := onePage_hasText t (tagsFor i (readTags cat)) name
    (tagsFor_mem i name (readTags cat) htag)
  have hs : serve (onPath .get tagPath (i, ()) ByteArray.empty) cat =
      (cat, htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat)))) := by
    rw [serve_get_tag_on i cat]
    unfold tagGet tagAnswer storedTodos
    simp [h, hf]
  have hstep := step_static (onPath .get tagPath (i, ()) ByteArray.empty) cat rows
    (htmlResponse Status.ok [] (onePage t (tagsFor i (readTags cat)))) h hs
  have hsj : serve (onPath .get apiTagPath (i, ()) ByteArray.empty) cat =
      (cat, jsonResponse Status.ok [] (tagsJson (tagsFor i (readTags cat)))) := by
    rw [serve_get_api_tag_on i cat]
    unfold jsonTagGet storedTodos
    simp [h, hf]
  have hstepj := step_static (onPath .get apiTagPath (i, ()) ByteArray.empty) cat rows
    (jsonResponse Status.ok [] (tagsJson (tagsFor i (readTags cat)))) h hsj
  refine ⟨by rw [hstep], by rw [hstep], htext, by rw [hstepj]⟩

/-- After `POST /todos/<i>/tags`, a trace that keeps that tag still shows it on
both tag reads. The item stays, and its title stays. Marking it done is allowed. -/
theorem tagged_get (name : String) (cat : Catalog) (rows : List (Nat × Task))
    (i : Nat) (t : Task) (h : readTodos cat = some rows) (hk : keyed rows)
    (hmem : (i, t) ∈ rows) (hfresh : (i, name) ∉ readTags cat)
    (reqs : List Request) (hs : ∀ req ∈ reqs, keepsTag req i name) :
    let cat' :=
      (run todo (todo.step (onPath .post tagPath (i, ()) name.toByteArray) cat).1 reqs).1
    ∃ rows', ∃ t',
      readTodos cat' = some rows' ∧
      keyed rows' ∧
      (i, t') ∈ rows' ∧
      t'.title = t.title ∧
      (i, name) ∈ readTags cat' ∧
      name ∈ tagsFor i (readTags cat') ∧
      (todo.step (onPath .get tagPath (i, ()) ByteArray.empty) cat').1 = cat' ∧
      (todo.step (onPath .get tagPath (i, ()) ByteArray.empty) cat').2 =
        htmlResponse Status.ok [] (onePage t' (tagsFor i (readTags cat'))) ∧
      HasText (onePage t' (tagsFor i (readTags cat'))) (" #" ++ name) ∧
      (todo.step (onPath .get apiTagPath (i, ()) ByteArray.empty) cat').2 =
        jsonResponse Status.ok [] (tagsJson (tagsFor i (readTags cat'))) := by
  intro cat'
  let postReq := onPath .post tagPath (i, ()) name.toByteArray
  have hopen := tag_opens name cat rows i t h hk hmem hfresh
  have hread1 : readTodos (todo.step postReq cat).1 = some rows := by
    simp only [postReq]
    exact hopen.1
  have htag1 : (i, name) ∈ readTags (todo.step postReq cat).1 := by
    simp only [postReq]
    rw [hopen.2]
    exact List.mem_cons_self
  have ht : ∃ task, (i, task) ∈ rows ∧ task.title = t.title := ⟨t, hmem, rfl⟩
  obtain ⟨rows', hrows, hk', ht'⟩ :=
    title_sticks (todo.step postReq cat).1 rows i t.title hread1 hk ht reqs
      (fun r hr => keepsTag_spares r i name (hs r hr))
  obtain ⟨_rowsT, _hrowsT, _hkT, htagR⟩ :=
    tag_sticks (todo.step postReq cat).1 rows i name hread1 hk htag1 reqs hs
  have hrows' : readTodos cat' = some rows' := by
    simpa [cat', postReq] using hrows
  have htag' : (i, name) ∈ readTags cat' := by
    simpa [cat', postReq] using htagR
  obtain ⟨t', hmem', htitle⟩ := ht'
  have hget := get_tagged cat' rows' i t' name hrows' hk' hmem' htag'
  exact ⟨rows', t', hrows', hk', hmem', htitle, htag',
    tagsFor_mem i name (readTags cat') htag', hget.1, hget.2.1, hget.2.2.1, hget.2.2.2⟩

end Todo
