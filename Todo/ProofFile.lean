/-
The page file after a todo command.

`Catalog.Filed` says `entries` fit in one snapshot and `file` reads back as those
entries. `todo.init` is one write of the empty `todos` list. A step stays filed
when the entries it stores still fit. A run stays filed when every prefix does.
A no-op step is the same catalog, so it does not commit again. Handlers are
`handlerCat`. Rows are `stepRows`. Writers are `Catalog.store`.
-/

import Todo.Http
import Todo.ProofAct
import Todo.ProofStep

namespace Todo

open Web
open Web.Http
open Web.Persist.Format
open Web.Rel

/-- Empty `todos` fits in one snapshot. The name is five bytes and the payload is `0`. -/
private theorem init_entries :
    (Catalog.write Catalog.empty rowCodec todosName
      (ofList ([] : List (Nat × Task)))).entries =
      [(todosName, (listCodec rowCodec).save ([] : List (Nat × Task)))] := by
  unfold Catalog.write
  rw [ofList_rows [] (by simp : ([] : List (Nat × Task)).Nodup)]
  dsimp only [Catalog.empty]
  rfl

private theorem init_snapshotOk :
    SnapshotOk (Catalog.write Catalog.empty rowCodec todosName
      (ofList ([] : List (Nat × Task)))).entries := by
  rw [init_entries]
  refine ⟨?_, ?_, ?_⟩
  · intro name payload hmem
    have heq : (name, payload) =
        (todosName, (listCodec rowCodec).save ([] : List (Nat × Task))) := by
      simpa [List.mem_singleton] using hmem
    injection heq with hname hpayload
    subst hname hpayload
    unfold todosName
    decide
  · intro name payload hmem
    have heq : (name, payload) =
        (todosName, (listCodec rowCodec).save ([] : List (Nat × Task))) := by
      simpa [List.mem_singleton] using hmem
    injection heq with hname hpayload
    subst hname hpayload
    decide
  · decide

/-- `todo.init` is the commit of one empty `todos` record. -/
theorem filed_init : Catalog.Filed todo.init := by
  rw [stepRows.init]
  exact Catalog.store.write Catalog.empty rowCodec todosName
    (ofList ([] : List (Nat × Task))) init_snapshotOk

private theorem deleteTodo_filed (cat : Catalog) (i : Nat)
    (hcat : Catalog.Filed cat) (hok : SnapshotOk (deleteTodo cat i).entries) :
    Catalog.Filed (deleteTodo cat i) := by
  have houter : deleteTodo cat i =
      Catalog.assignFrom cat
        (Catalog.assign cat rowCodec todosName (dropQuery todosRel i))
        tagCodec tagsName (dropTagsOf todosRel tagsRel i) := rfl
  rw [houter] at hok ⊢
  exact Catalog.store.assignFrom1 cat cat rowCodec todosName (dropQuery todosRel i)
    tagCodec tagsName (dropTagsOf todosRel tagsRel i) hcat hok

private theorem publishPrivate_filed (cat : Catalog) (name : String) (i : Nat)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (publishPrivate cat name i).entries) :
    Catalog.Filed (publishPrivate cat name i) := by
  have houter : publishPrivate cat name i =
      Catalog.assign
        (Catalog.assign cat rowCodec todosName (publishQuery todosRel privateRel name i))
        privateCodec privateName (dropPrivateQuery privateRel name i) := rfl
  rw [houter] at hok ⊢
  exact Catalog.store.assign2 cat rowCodec todosName
    (publishQuery todosRel privateRel name i)
    privateCodec privateName (dropPrivateQuery privateRel name i) hcat hok

private theorem concealPublic_filed (cat : Catalog) (name : String) (i : Nat)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (concealPublic cat name i).entries) :
    Catalog.Filed (concealPublic cat name i) := by
  have houter : concealPublic cat name i =
      Catalog.assignFrom cat
        (Catalog.assign
          (Catalog.assign cat privateCodec privateName
            (concealQuery todosRel privateRel name i))
          rowCodec todosName (dropQuery todosRel i))
        tagCodec tagsName (dropTagsOf todosRel tagsRel i) := rfl
  rw [houter] at hok ⊢
  exact Catalog.store.assignFrom2 cat cat
    privateCodec privateName (concealQuery todosRel privateRel name i)
    rowCodec todosName (dropQuery todosRel i)
    tagCodec tagsName (dropTagsOf todosRel tagsRel i) hcat hok

private theorem postTitle_filed (cat : Catalog) (title : Option String)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (postTitle cat title).1.entries) :
    Catalog.Filed (postTitle cat title).1 := by
  cases title with
  | none =>
    unfold postTitle at hok ⊢
    exact hcat
  | some title =>
    unfold postTitle postTodos storeTodos at hok ⊢
    exact Catalog.store.assign cat rowCodec todosName (addQuery todosRel title) hcat hok

private theorem putTodo_filed (cat : Catalog) (i : Nat)
    (hcat : Catalog.Filed cat) (hok : SnapshotOk (putTodo cat i).1.entries) :
    Catalog.Filed (putTodo cat i).1 := by
  unfold putTodo markTodo storeTodos at hok ⊢
  exact Catalog.store.assign cat rowCodec todosName (markQuery todosRel i) hcat hok

private theorem dropTodo_filed (cat : Catalog) (i : Nat)
    (hcat : Catalog.Filed cat) (hok : SnapshotOk (dropTodo cat i).1.entries) :
    Catalog.Filed (dropTodo cat i).1 := by
  unfold dropTodo at hok ⊢
  exact deleteTodo_filed cat i hcat hok

private theorem postName_filed (cat : Catalog) (i : Nat) (name : Option String)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (postName cat i name).1.entries) :
    Catalog.Filed (postName cat i name).1 := by
  cases hfound : foundItem i (storedTodos cat) with
  | none =>
    unfold postName at hok ⊢
    rw [hfound] at hok ⊢
    exact hcat
  | some _ =>
    cases name with
    | none =>
      unfold postName at hok ⊢
      rw [hfound] at hok ⊢
      exact hcat
    | some n =>
      unfold postName at hok ⊢
      rw [hfound] at hok ⊢
      unfold addTag storeTags at hok ⊢
      exact Catalog.store.assign cat tagCodec tagsName
        (addTagQuery todosRel tagsRel i n) hcat hok

private theorem dropName_filed (cat : Catalog) (i : Nat) (name : Option String)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (dropName cat i name).1.entries) :
    Catalog.Filed (dropName cat i name).1 := by
  cases hfound : foundItem i (storedTodos cat) with
  | none =>
    unfold dropName at hok ⊢
    rw [hfound] at hok ⊢
    exact hcat
  | some _ =>
    cases name with
    | none =>
      unfold dropName at hok ⊢
      rw [hfound] at hok ⊢
      exact hcat
    | some n =>
      have h1 : (dropName cat i (some n)).1 = removeTag cat i n := by
        unfold dropName
        rw [hfound]
        dsimp only
        split <;> rfl
      rw [h1] at hok ⊢
      unfold removeTag storeTags at hok ⊢
      exact Catalog.store.assign cat tagCodec tagsName
        (removeTagQuery todosRel tagsRel i n) hcat hok

private theorem openAccount_filed (cat : Catalog) (cred : Option (String × String))
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (openAccount cat cred).1.entries) :
    Catalog.Filed (openAccount cat cred).1 := by
  cases cred with
  | none =>
    unfold openAccount at hok ⊢
    exact hcat
  | some cred =>
    cases cred with
    | mk name secret =>
      have h1 : (openAccount cat (some (name, secret))).1 = signUp cat name secret := by
        unfold openAccount
        dsimp only
        split <;> rfl
      rw [h1] at hok ⊢
      unfold signUp storeUsers at hok ⊢
      exact Catalog.store.assign cat userCodec usersName
        (signUpQuery usersRel name secret) hcat hok

private theorem openSession_filed (cat : Catalog) (cred : Option (String × String))
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (openSession cat cred).1.entries) :
    Catalog.Filed (openSession cat cred).1 := by
  cases cred with
  | none =>
    unfold openSession at hok ⊢
    exact hcat
  | some cred =>
    cases cred with
    | mk name secret =>
      unfold openSession signIn storeSession at hok ⊢
      exact Catalog.store.assign cat stringCodec sessionName
        (signInQuery usersRel sessionRel name secret) hcat hok

private theorem postPrivate_filed (cat : Catalog) (title : Option String)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (postPrivate cat title).1.entries) :
    Catalog.Filed (postPrivate cat title).1 := by
  cases title with
  | none =>
    unfold postPrivate at hok ⊢
    exact hcat
  | some title =>
    cases hsigned : signed cat with
    | none =>
      have h1 : (postPrivate cat (some title)).1 = cat := by
        unfold postPrivate branch
        simp [hsigned]
      rw [h1] at hok ⊢
      exact hcat
    | some name =>
      have h1 : (postPrivate cat (some title)).1 = addPrivate cat name title := by
        unfold postPrivate branch
        simp [hsigned]
      rw [h1] at hok ⊢
      unfold addPrivate storePrivate at hok ⊢
      exact Catalog.store.assign cat privateCodec privateName
        (addPrivateQuery privateRel name title) hcat hok

private theorem putPrivate_filed (cat : Catalog) (i : Nat)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (putPrivate cat i).1.entries) :
    Catalog.Filed (putPrivate cat i).1 := by
  cases hsigned : signed cat with
  | none =>
    have h1 : (putPrivate cat i).1 = cat := by
      unfold putPrivate branch
      simp [hsigned]
    rw [h1] at hok ⊢
    exact hcat
  | some name =>
    have h1 : (putPrivate cat i).1 = markPrivate cat name i := by
      unfold putPrivate branch
      simp [hsigned]
    rw [h1] at hok ⊢
    unfold markPrivate storePrivate at hok ⊢
    exact Catalog.store.assign cat privateCodec privateName
      (markPrivateQuery privateRel name i) hcat hok

private theorem dropPrivate_filed (cat : Catalog) (i : Nat)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (dropPrivate cat i).1.entries) :
    Catalog.Filed (dropPrivate cat i).1 := by
  cases hsigned : signed cat with
  | none =>
    have h1 : (dropPrivate cat i).1 = cat := by
      unfold dropPrivate branch
      simp [hsigned]
    rw [h1] at hok ⊢
    exact hcat
  | some name =>
    have h1 : (dropPrivate cat i).1 = deletePrivate cat name i := by
      unfold dropPrivate branch
      simp [hsigned]
    rw [h1] at hok ⊢
    unfold deletePrivate storePrivate at hok ⊢
    exact Catalog.store.assign cat privateCodec privateName
      (dropPrivateQuery privateRel name i) hcat hok

private theorem postPublish_filed (cat : Catalog) (i : Nat)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (postPublish cat i).1.entries) :
    Catalog.Filed (postPublish cat i).1 := by
  cases hsigned : signed cat with
  | none =>
    have h1 : (postPublish cat i).1 = cat := by
      unfold postPublish
      simp [hsigned]
    rw [h1] at hok ⊢
    exact hcat
  | some name =>
    have h1 : (postPublish cat i).1 = publishPrivate cat name i := by
      unfold postPublish
      simp [hsigned]
    rw [h1] at hok ⊢
    exact publishPrivate_filed cat name i hcat hok

private theorem postConceal_filed (cat : Catalog) (i : Nat)
    (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (postConceal cat i).1.entries) :
    Catalog.Filed (postConceal cat i).1 := by
  cases hsigned : signed cat with
  | none =>
    have h1 : (postConceal cat i).1 = cat := by
      unfold postConceal
      simp [hsigned]
    rw [h1] at hok ⊢
    exact hcat
  | some name =>
    have h1 : (postConceal cat i).1 = concealPublic cat name i := by
      unfold postConceal
      simp [hsigned]
    rw [h1] at hok ⊢
    exact concealPublic_filed cat name i hcat hok

/-- `Filed cat` and a snapshot bound on the handler's entries give `Filed` of that handler. -/
private def stepPreserves (cat : Catalog) (result : Catalog × Response) : Prop :=
  Catalog.Filed cat → SnapshotOk result.1.entries → Catalog.Filed result.1

private theorem stays {Params : Type} (handler : Act Catalog Params)
    (hfst : ∀ (p : Params) (req : Request) (cat : Catalog), (handler p req cat).1 = cat)
    (cat : Catalog) (params : Params) (req : Request) :
    stepPreserves cat (handler params req cat) := by
  intro hcat _
  rw [hfst params req cat]
  exact hcat

private theorem same_act {Params : Type} (cat : Catalog)
    (r : Resource Catalog Params) (m : Method) (handler : Act Catalog Params)
    (hhandler : r.act m = some handler) {req : Request} (hm : req.method = m)
    {act : Act Catalog Params} {params : Params}
    (hverb : r.act req.method = some act)
    (hpres : stepPreserves cat (handler params req cat)) :
    stepPreserves cat (act params req cat) := by
  rw [hm] at hverb
  rw [hhandler] at hverb
  injection hverb with heq
  subst heq
  exact hpres

private theorem miss_act {Params : Type} (r : Resource Catalog Params) (m : Method)
    (hnone : r.act m = none) {req : Request} (hm : req.method = m)
    {act : Act Catalog Params} (hverb : r.act req.method = some act) : False := by
  rw [hm, hnone] at hverb
  cases hverb

private theorem listPost_preserves (cat : Catalog) (params : Unit) (req : Request) :
    stepPreserves cat (listPost params req cat) := by
  cases params
  intro hcat hok
  rw [handlerCat.listPost req cat] at hok ⊢
  exact postTitle_filed cat (String.fromUTF8? req.body) hcat hok

private theorem itemPut_preserves (cat : Catalog) (params : Nat × Unit) (req : Request) :
    stepPreserves cat (itemPut params req cat) := by
  intro hcat hok
  rw [handlerCat.itemPut params req cat] at hok ⊢
  exact putTodo_filed cat params.1 hcat hok

private theorem itemDelete_preserves (cat : Catalog) (params : Nat × Unit) (req : Request) :
    stepPreserves cat (itemDelete params req cat) := by
  intro hcat hok
  rw [handlerCat.itemDelete params req cat] at hok ⊢
  exact dropTodo_filed cat params.1 hcat hok

private theorem tagPost_preserves (cat : Catalog) (params : Nat × Unit) (req : Request) :
    stepPreserves cat (tagPost params req cat) := by
  intro hcat hok
  rw [handlerCat.tagPost params req cat] at hok ⊢
  exact postName_filed cat params.1 (String.fromUTF8? req.body) hcat hok

private theorem tagDelete_preserves (cat : Catalog) (params : Nat × Unit) (req : Request) :
    stepPreserves cat (tagDelete params req cat) := by
  intro hcat hok
  rw [handlerCat.tagDelete params req cat] at hok ⊢
  exact dropName_filed cat params.1 (String.fromUTF8? req.body) hcat hok

private theorem jsonListPost_preserves (cat : Catalog) (params : Unit) (req : Request) :
    stepPreserves cat (jsonListPost params req cat) := by
  cases params
  intro hcat hok
  rw [handlerCat.jsonListPost req cat] at hok ⊢
  exact postTitle_filed cat (req.readJson >>= titleOf) hcat hok

private theorem jsonItemPut_preserves (cat : Catalog) (params : Nat × Unit) (req : Request) :
    stepPreserves cat (jsonItemPut params req cat) := by
  intro hcat hok
  rw [handlerCat.jsonItemPut params req cat] at hok ⊢
  exact putTodo_filed cat params.1 hcat hok

private theorem jsonItemDelete_preserves (cat : Catalog) (params : Nat × Unit)
    (req : Request) : stepPreserves cat (jsonItemDelete params req cat) := by
  intro hcat hok
  rw [handlerCat.jsonItemDelete params req cat] at hok ⊢
  exact dropTodo_filed cat params.1 hcat hok

private theorem jsonTagPost_preserves (cat : Catalog) (params : Nat × Unit) (req : Request) :
    stepPreserves cat (jsonTagPost params req cat) := by
  intro hcat hok
  rw [handlerCat.jsonTagPost params req cat] at hok ⊢
  exact postName_filed cat params.1 (req.readJson >>= nameOf) hcat hok

private theorem jsonTagDelete_preserves (cat : Catalog) (params : Nat × Unit)
    (req : Request) : stepPreserves cat (jsonTagDelete params req cat) := by
  intro hcat hok
  rw [handlerCat.jsonTagDelete params req cat] at hok ⊢
  exact dropName_filed cat params.1 (req.readJson >>= nameOf) hcat hok

private theorem jsonSignUp_preserves (cat : Catalog) (params : Unit) (req : Request) :
    stepPreserves cat (jsonSignUp params req cat) := by
  cases params
  intro hcat hok
  rw [handlerCat.jsonSignUp req cat] at hok ⊢
  exact openAccount_filed cat (req.readJson >>= credOf) hcat hok

private theorem jsonSignIn_preserves (cat : Catalog) (params : Unit) (req : Request) :
    stepPreserves cat (jsonSignIn params req cat) := by
  cases params
  intro hcat hok
  rw [handlerCat.jsonSignIn req cat] at hok ⊢
  exact openSession_filed cat (req.readJson >>= credOf) hcat hok

private theorem jsonPrivatePost_preserves (cat : Catalog) (params : Unit) (req : Request) :
    stepPreserves cat (jsonPrivatePost params req cat) := by
  cases params
  intro hcat hok
  rw [handlerCat.jsonPrivatePost req cat] at hok ⊢
  exact postPrivate_filed cat (req.readJson >>= titleOf) hcat hok

private theorem jsonPrivatePut_preserves (cat : Catalog) (params : Nat × Unit)
    (req : Request) : stepPreserves cat (jsonPrivatePut params req cat) := by
  intro hcat hok
  rw [handlerCat.jsonPrivatePut params req cat] at hok ⊢
  exact putPrivate_filed cat params.1 hcat hok

private theorem jsonPrivateDelete_preserves (cat : Catalog) (params : Nat × Unit)
    (req : Request) : stepPreserves cat (jsonPrivateDelete params req cat) := by
  intro hcat hok
  rw [handlerCat.jsonPrivateDelete params req cat] at hok ⊢
  exact dropPrivate_filed cat params.1 hcat hok

private theorem jsonPublish_preserves (cat : Catalog) (params : Nat × Unit) (req : Request) :
    stepPreserves cat (jsonPublish params req cat) := by
  intro hcat hok
  rw [handlerCat.jsonPublish params req cat] at hok ⊢
  exact postPublish_filed cat params.1 hcat hok

private theorem jsonConceal_preserves (cat : Catalog) (params : Nat × Unit) (req : Request) :
    stepPreserves cat (jsonConceal params req cat) := by
  intro hcat hok
  rw [handlerCat.jsonConceal params req cat] at hok ⊢
  exact postConceal_filed cat params.1 hcat hok

private theorem list_act (req : Request) (cat : Catalog) :
    ∀ act params, listResource.act req.method = some act →
      matchSegs listResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    exact same_act cat listResource .get listGet rfl hm hverb
      (stays listGet handlerCat.listGet cat params req)
  | head =>
    exact same_act cat listResource .head listGet rfl hm hverb
      (stays listGet handlerCat.listGet cat params req)
  | post =>
    exact same_act cat listResource .post listPost rfl hm hverb
      (listPost_preserves cat params req)
  | put =>
    cases miss_act listResource .put rfl hm hverb
  | delete =>
    cases miss_act listResource .delete rfl hm hverb

private theorem item_act (req : Request) (cat : Catalog) :
    ∀ act params, itemResource.act req.method = some act →
      matchSegs itemResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    exact same_act cat itemResource .get itemGet rfl hm hverb
      (stays itemGet handlerCat.itemGet cat params req)
  | head =>
    exact same_act cat itemResource .head itemGet rfl hm hverb
      (stays itemGet handlerCat.itemGet cat params req)
  | post =>
    cases miss_act itemResource .post rfl hm hverb
  | put =>
    exact same_act cat itemResource .put itemPut rfl hm hverb
      (itemPut_preserves cat params req)
  | delete =>
    exact same_act cat itemResource .delete itemDelete rfl hm hverb
      (itemDelete_preserves cat params req)

private theorem tag_act (req : Request) (cat : Catalog) :
    ∀ act params, tagResource.act req.method = some act →
      matchSegs tagResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    exact same_act cat tagResource .get tagGet rfl hm hverb
      (stays tagGet handlerCat.tagGet cat params req)
  | head =>
    exact same_act cat tagResource .head tagGet rfl hm hverb
      (stays tagGet handlerCat.tagGet cat params req)
  | post =>
    exact same_act cat tagResource .post tagPost rfl hm hverb
      (tagPost_preserves cat params req)
  | put =>
    cases miss_act tagResource .put rfl hm hverb
  | delete =>
    exact same_act cat tagResource .delete tagDelete rfl hm hverb
      (tagDelete_preserves cat params req)

private theorem apiList_act (req : Request) (cat : Catalog) :
    ∀ act params, apiListResource.act req.method = some act →
      matchSegs apiListResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    exact same_act cat apiListResource .get jsonListGet rfl hm hverb
      (stays jsonListGet handlerCat.jsonListGet cat params req)
  | head =>
    exact same_act cat apiListResource .head jsonListGet rfl hm hverb
      (stays jsonListGet handlerCat.jsonListGet cat params req)
  | post =>
    exact same_act cat apiListResource .post jsonListPost rfl hm hverb
      (jsonListPost_preserves cat params req)
  | put =>
    cases miss_act apiListResource .put rfl hm hverb
  | delete =>
    cases miss_act apiListResource .delete rfl hm hverb

private theorem apiItem_act (req : Request) (cat : Catalog) :
    ∀ act params, apiItemResource.act req.method = some act →
      matchSegs apiItemResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    exact same_act cat apiItemResource .get jsonItemGet rfl hm hverb
      (stays jsonItemGet handlerCat.jsonItemGet cat params req)
  | head =>
    exact same_act cat apiItemResource .head jsonItemGet rfl hm hverb
      (stays jsonItemGet handlerCat.jsonItemGet cat params req)
  | post =>
    cases miss_act apiItemResource .post rfl hm hverb
  | put =>
    exact same_act cat apiItemResource .put jsonItemPut rfl hm hverb
      (jsonItemPut_preserves cat params req)
  | delete =>
    exact same_act cat apiItemResource .delete jsonItemDelete rfl hm hverb
      (jsonItemDelete_preserves cat params req)

private theorem apiTag_act (req : Request) (cat : Catalog) :
    ∀ act params, apiTagResource.act req.method = some act →
      matchSegs apiTagResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    exact same_act cat apiTagResource .get jsonTagGet rfl hm hverb
      (stays jsonTagGet handlerCat.jsonTagGet cat params req)
  | head =>
    exact same_act cat apiTagResource .head jsonTagGet rfl hm hverb
      (stays jsonTagGet handlerCat.jsonTagGet cat params req)
  | post =>
    exact same_act cat apiTagResource .post jsonTagPost rfl hm hverb
      (jsonTagPost_preserves cat params req)
  | put =>
    cases miss_act apiTagResource .put rfl hm hverb
  | delete =>
    exact same_act cat apiTagResource .delete jsonTagDelete rfl hm hverb
      (jsonTagDelete_preserves cat params req)

private theorem user_act (req : Request) (cat : Catalog) :
    ∀ act params, userResource.act req.method = some act →
      matchSegs userResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    cases miss_act userResource .get rfl hm hverb
  | head =>
    cases miss_act userResource .head rfl hm hverb
  | post =>
    exact same_act cat userResource .post jsonSignUp rfl hm hverb
      (jsonSignUp_preserves cat params req)
  | put =>
    cases miss_act userResource .put rfl hm hverb
  | delete =>
    cases miss_act userResource .delete rfl hm hverb

private theorem session_act (req : Request) (cat : Catalog) :
    ∀ act params, sessionResource.act req.method = some act →
      matchSegs sessionResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    cases miss_act sessionResource .get rfl hm hverb
  | head =>
    cases miss_act sessionResource .head rfl hm hverb
  | post =>
    exact same_act cat sessionResource .post jsonSignIn rfl hm hverb
      (jsonSignIn_preserves cat params req)
  | put =>
    cases miss_act sessionResource .put rfl hm hverb
  | delete =>
    cases miss_act sessionResource .delete rfl hm hverb

private theorem privateList_act (req : Request) (cat : Catalog) :
    ∀ act params, privateListResource.act req.method = some act →
      matchSegs privateListResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    exact same_act cat privateListResource .get jsonPrivateGet rfl hm hverb
      (stays jsonPrivateGet handlerCat.jsonPrivateGet cat params req)
  | head =>
    exact same_act cat privateListResource .head jsonPrivateGet rfl hm hverb
      (stays jsonPrivateGet handlerCat.jsonPrivateGet cat params req)
  | post =>
    exact same_act cat privateListResource .post jsonPrivatePost rfl hm hverb
      (jsonPrivatePost_preserves cat params req)
  | put =>
    cases miss_act privateListResource .put rfl hm hverb
  | delete =>
    cases miss_act privateListResource .delete rfl hm hverb

private theorem privateItem_act (req : Request) (cat : Catalog) :
    ∀ act params, privateItemResource.act req.method = some act →
      matchSegs privateItemResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    cases miss_act privateItemResource .get rfl hm hverb
  | head =>
    cases miss_act privateItemResource .head rfl hm hverb
  | post =>
    cases miss_act privateItemResource .post rfl hm hverb
  | put =>
    exact same_act cat privateItemResource .put jsonPrivatePut rfl hm hverb
      (jsonPrivatePut_preserves cat params req)
  | delete =>
    exact same_act cat privateItemResource .delete jsonPrivateDelete rfl hm hverb
      (jsonPrivateDelete_preserves cat params req)

private theorem publish_act (req : Request) (cat : Catalog) :
    ∀ act params, publishResource.act req.method = some act →
      matchSegs publishResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    cases miss_act publishResource .get rfl hm hverb
  | head =>
    cases miss_act publishResource .head rfl hm hverb
  | post =>
    exact same_act cat publishResource .post jsonPublish rfl hm hverb
      (jsonPublish_preserves cat params req)
  | put =>
    cases miss_act publishResource .put rfl hm hverb
  | delete =>
    cases miss_act publishResource .delete rfl hm hverb

private theorem conceal_act (req : Request) (cat : Catalog) :
    ∀ act params, concealResource.act req.method = some act →
      matchSegs concealResource.path (splitAbs req.target.path) = some params →
      stepPreserves cat (act params req cat) := by
  intro act params hverb _
  cases hm : req.method with
  | get =>
    cases miss_act concealResource .get rfl hm hverb
  | head =>
    cases miss_act concealResource .head rfl hm hverb
  | post =>
    cases miss_act concealResource .post rfl hm hverb
  | put =>
    exact same_act cat concealResource .put jsonConceal rfl hm hverb
      (jsonConceal_preserves cat params req)
  | delete =>
    cases miss_act concealResource .delete rfl hm hverb

private theorem missed_preserves (req : Request) (cat : Catalog) :
    stepPreserves cat (missed req cat) := by
  intro hcat _
  rw [handlerCat.missed req cat]
  exact hcat

private theorem routes_preserves (req : Request) (cat : Catalog) :
    RoutesOk req cat (stepPreserves cat) todoResources := by
  unfold todoResources
  refine RoutesOk.cons listResource _ ?_ (list_act req cat)
  refine RoutesOk.cons itemResource _ ?_ (item_act req cat)
  refine RoutesOk.cons tagResource _ ?_ (tag_act req cat)
  refine RoutesOk.cons apiListResource _ ?_ (apiList_act req cat)
  refine RoutesOk.cons apiItemResource _ ?_ (apiItem_act req cat)
  refine RoutesOk.cons apiTagResource _ ?_ (apiTag_act req cat)
  refine RoutesOk.cons userResource _ ?_ (user_act req cat)
  refine RoutesOk.cons sessionResource _ ?_ (session_act req cat)
  refine RoutesOk.cons privateListResource _ ?_ (privateList_act req cat)
  refine RoutesOk.cons privateItemResource _ ?_ (privateItem_act req cat)
  refine RoutesOk.cons publishResource _ ?_ (publish_act req cat)
  refine RoutesOk.cons concealResource _ ?_ (conceal_act req cat)
  exact RoutesOk.nil

/-- One request keeps the file when the entries it would store still fit. -/
theorem filed_step (req : Request) (cat : Catalog) (hcat : Catalog.Filed cat)
    (hok : SnapshotOk (todo.step req cat).1.entries) :
    Catalog.Filed (todo.step req cat).1 := by
  rw [stepRows.run] at hok ⊢
  exact dispatchResourcesOr_ok (missed_preserves req cat) (routes_preserves req cat) hcat hok

/-- Every prefix fits, so the run from `todo.init` is filed. `app_readable` is the rows. -/
theorem filed_run (reqs : List Request)
    (hok : ∀ done rest, reqs = done ++ rest →
      SnapshotOk (run todo todo.init done).1.entries) :
    Catalog.Filed (run todo todo.init reqs).1 :=
  run_ind_side todo Catalog.Filed (fun cat => SnapshotOk cat.entries) filed_init
    (fun req cat => filed_step req cat) reqs hok

theorem filed_run_readable (reqs : List Request)
    (hok : ∀ done rest, reqs = done ++ rest →
      SnapshotOk (run todo todo.init done).1.entries) :
    Catalog.Filed (run todo todo.init reqs).1 ∧
      ∃ rows, readTodos (run todo todo.init reqs).1 = some rows :=
  ⟨filed_run reqs hok, stepRows.readable reqs⟩

/-- The `todos` bytes in the snapshot are the bytes `readTodos` decoded. -/
theorem snapshot_todos (cat : Catalog) (rows : List (Nat × Task))
    (hcat : Catalog.Filed cat) (h : readTodos cat = some rows) :
    ∃ records bytes,
      readSnapshot cat.file = .ok records ∧
      records = cat.entries ∧
      fetch records todosName = some bytes ∧
      (loadExact (listCodec rowCodec) bytes).map (·.eraseDups) = some rows :=
  Catalog.filed_rows cat rowCodec todosName rows hcat h

theorem read_keeps_file (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hm : req.method = .get ∨ req.method = .head) :
    (todo.step req cat).1.file = cat.file := by
  rw [stepRows.keeps req cat rows h hm]

theorem put_miss_file (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hle : rows.length ≤ i) :
    (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1.file = cat.file := by
  rw [stepRows.putMiss cat rows i h hi hle]

theorem put_done_keeps_file (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hd : doneAt rows i) :
    (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1.file = cat.file := by
  rw [stepRows.putDone cat rows i h hi hd]

theorem delete_miss_file (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hle : rows.length ≤ i) :
    (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1.file =
      cat.file := by
  rw [stepRows.deleteMiss cat rows i h hi hle]

theorem post_invalid_file (req : Request) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) (hm : req.method = .post)
    (hp : matchSegs todoListPath (splitAbs req.target.path) = some ())
    (hbad : String.fromUTF8? req.body = none) :
    (todo.step req cat).1.file = cat.file := by
  rw [stepRows.postInvalid req cat rows h hm hp hbad]

theorem post_root_file (body : ByteArray) (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    (todo.step (Request.post Target.root body) cat).1.file = cat.file := by
  rw [stepRows.postRoot body cat rows h]

theorem snapshot_post_adds (title : String) (cat : Catalog) (rows : List (Nat × Task))
    (hcat : Catalog.Filed cat) (h : readTodos cat = some rows) (hi : indexed rows)
    (hok : SnapshotOk
      (todo.step (onPath .post todoListPath () title.toByteArray) cat).1.entries) :
    let next := (todo.step (onPath .post todoListPath () title.toByteArray) cat).1
    let added := rows ++ [(rows.length, { title := title, done := false })]
    ∃ records bytes,
      Catalog.Filed next ∧
      readSnapshot next.file = .ok records ∧
      fetch records todosName = some bytes ∧
      (loadExact (listCodec rowCodec) bytes).map (·.eraseDups) = some added := by
  intro next added
  have hfiled := filed_step (onPath .post todoListPath () title.toByteArray) cat hcat hok
  have hrows := stepRows.postAdds title cat rows h hi
  obtain ⟨records, bytes, hread, _, hfetch, hload⟩ := snapshot_todos next added hfiled hrows
  exact ⟨records, bytes, hfiled, hread, hfetch, hload⟩

theorem snapshot_put_marks (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (hcat : Catalog.Filed cat) (h : readTodos cat = some rows) (hi : indexed rows)
    (hok : SnapshotOk
      (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1.entries) :
    let next := (todo.step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat).1
    let marked := rows.map (markAt i)
    ∃ records bytes,
      Catalog.Filed next ∧
      readSnapshot next.file = .ok records ∧
      fetch records todosName = some bytes ∧
      (loadExact (listCodec rowCodec) bytes).map (·.eraseDups) = some marked := by
  intro next marked
  have hfiled := filed_step (onPath .put todoItemPath (i, ()) ByteArray.empty) cat hcat hok
  have hrows := stepRows.putMarks cat rows i h hi
  obtain ⟨records, bytes, hread, _, hfetch, hload⟩ := snapshot_todos next marked hfiled hrows
  exact ⟨records, bytes, hfiled, hread, hfetch, hload⟩

theorem snapshot_delete_removes (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (hcat : Catalog.Filed cat) (h : readTodos cat = some rows) (hi : indexed rows)
    (hlt : i < rows.length)
    (hok : SnapshotOk
      (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1.entries) :
    let next := (todo.step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat).1
    let kept := rows.eraseIdx i
    ∃ records bytes,
      Catalog.Filed next ∧
      readSnapshot next.file = .ok records ∧
      fetch records todosName = some bytes ∧
      (loadExact (listCodec rowCodec) bytes).map (·.eraseDups) = some kept := by
  intro next kept
  have hfiled := filed_step (onPath .delete todoItemPath (i, ()) ByteArray.empty) cat hcat hok
  have hrows := (stepRows.deleteRemoves cat rows i h hi hlt).1
  obtain ⟨records, bytes, hread, _, hfetch, hload⟩ := snapshot_todos next kept hfiled hrows
  exact ⟨records, bytes, hfiled, hread, hfetch, hload⟩

end Todo
