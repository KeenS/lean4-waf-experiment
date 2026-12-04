/-
The catalog a todo handler returns.

Each equation is the first component of one handler. A read returns the same
catalog. A write returns the `Todo.Logic` command that handler runs. This file
does not mention a status, a page, or the page file.
-/

import Todo.Http

namespace Todo

open Web
open Web.Http
open Web.Rel

theorem listGet_cat (p : Unit) (req : Request) (cat : Catalog) :
    (listGet p req cat).1 = cat := rfl

theorem listPost_cat (req : Request) (cat : Catalog) :
    (listPost () req cat).1 = (postTitle cat (String.fromUTF8? req.body)).1 := rfl

theorem itemGet_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (itemGet p req cat).1 = cat := by
  unfold itemGet
  split <;> rfl

theorem itemPut_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (itemPut p req cat).1 = (putTodo cat p.1).1 := rfl

theorem itemDelete_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (itemDelete p req cat).1 = (dropTodo cat p.1).1 := rfl

theorem tagGet_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (tagGet p req cat).1 = cat := rfl

theorem tagPost_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (tagPost p req cat).1 =
      (postName cat p.1 (String.fromUTF8? req.body)).1 := rfl

theorem tagDelete_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (tagDelete p req cat).1 =
      (dropName cat p.1 (String.fromUTF8? req.body)).1 := rfl

theorem jsonListGet_cat (p : Unit) (req : Request) (cat : Catalog) :
    (jsonListGet p req cat).1 = cat := rfl

theorem jsonListPost_cat (req : Request) (cat : Catalog) :
    (jsonListPost () req cat).1 =
      (postTitle cat (req.readJson >>= titleOf)).1 := rfl

theorem jsonItemGet_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonItemGet p req cat).1 = cat := by
  unfold jsonItemGet
  split <;> rfl

theorem jsonItemPut_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonItemPut p req cat).1 = (putTodo cat p.1).1 := rfl

theorem jsonItemDelete_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonItemDelete p req cat).1 = (dropTodo cat p.1).1 := rfl

theorem jsonTagGet_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonTagGet p req cat).1 = cat := by
  unfold jsonTagGet
  split <;> rfl

theorem jsonTagPost_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonTagPost p req cat).1 =
      (postName cat p.1 (req.readJson >>= nameOf)).1 := rfl

theorem jsonTagDelete_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonTagDelete p req cat).1 =
      (dropName cat p.1 (req.readJson >>= nameOf)).1 := rfl

theorem jsonSignUp_cat (req : Request) (cat : Catalog) :
    (jsonSignUp () req cat).1 =
      (openAccount cat (req.readJson >>= credOf)).1 := rfl

theorem jsonSignIn_cat (req : Request) (cat : Catalog) :
    (jsonSignIn () req cat).1 =
      (openSession cat (req.readJson >>= credOf)).1 := rfl

theorem jsonPrivateGet_cat (p : Unit) (req : Request) (cat : Catalog) :
    (jsonPrivateGet p req cat).1 = cat := by
  unfold jsonPrivateGet
  split <;> rfl

theorem jsonPrivatePost_cat (req : Request) (cat : Catalog) :
    (jsonPrivatePost () req cat).1 =
      (postPrivate cat (req.readJson >>= titleOf)).1 := rfl

theorem jsonPrivatePut_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonPrivatePut p req cat).1 = (putPrivate cat p.1).1 := rfl

theorem jsonPrivateDelete_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonPrivateDelete p req cat).1 = (dropPrivate cat p.1).1 := rfl

theorem jsonPublish_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonPublish p req cat).1 = (postPublish cat p.1).1 := rfl

theorem jsonConceal_cat (p : Nat × Unit) (req : Request) (cat : Catalog) :
    (jsonConceal p req cat).1 = (postConceal cat p.1).1 := rfl

theorem missed_cat (req : Request) (cat : Catalog) : (missed req cat).1 = cat := rfl

/-- The catalog each handler returns. The file layer uses this and does not unfold a handler. -/
structure HandlerCat where
  listGet : ∀ (p : Unit) (req : Request) (cat : Catalog), (Todo.listGet p req cat).1 = cat
  listPost : ∀ (req : Request) (cat : Catalog),
    (Todo.listPost () req cat).1 = (postTitle cat (String.fromUTF8? req.body)).1
  itemGet : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog), (Todo.itemGet p req cat).1 = cat
  itemPut : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.itemPut p req cat).1 = (putTodo cat p.1).1
  itemDelete : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.itemDelete p req cat).1 = (dropTodo cat p.1).1
  tagGet : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog), (Todo.tagGet p req cat).1 = cat
  tagPost : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.tagPost p req cat).1 = (postName cat p.1 (String.fromUTF8? req.body)).1
  tagDelete : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.tagDelete p req cat).1 = (dropName cat p.1 (String.fromUTF8? req.body)).1
  jsonListGet : ∀ (p : Unit) (req : Request) (cat : Catalog), (Todo.jsonListGet p req cat).1 = cat
  jsonListPost : ∀ (req : Request) (cat : Catalog),
    (Todo.jsonListPost () req cat).1 = (postTitle cat (req.readJson >>= titleOf)).1
  jsonItemGet : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonItemGet p req cat).1 = cat
  jsonItemPut : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonItemPut p req cat).1 = (putTodo cat p.1).1
  jsonItemDelete : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonItemDelete p req cat).1 = (dropTodo cat p.1).1
  jsonTagGet : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonTagGet p req cat).1 = cat
  jsonTagPost : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonTagPost p req cat).1 = (postName cat p.1 (req.readJson >>= nameOf)).1
  jsonTagDelete : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonTagDelete p req cat).1 = (dropName cat p.1 (req.readJson >>= nameOf)).1
  jsonSignUp : ∀ (req : Request) (cat : Catalog),
    (Todo.jsonSignUp () req cat).1 = (openAccount cat (req.readJson >>= credOf)).1
  jsonSignIn : ∀ (req : Request) (cat : Catalog),
    (Todo.jsonSignIn () req cat).1 = (openSession cat (req.readJson >>= credOf)).1
  jsonPrivateGet : ∀ (p : Unit) (req : Request) (cat : Catalog),
    (Todo.jsonPrivateGet p req cat).1 = cat
  jsonPrivatePost : ∀ (req : Request) (cat : Catalog),
    (Todo.jsonPrivatePost () req cat).1 = (postPrivate cat (req.readJson >>= titleOf)).1
  jsonPrivatePut : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonPrivatePut p req cat).1 = (putPrivate cat p.1).1
  jsonPrivateDelete : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonPrivateDelete p req cat).1 = (dropPrivate cat p.1).1
  jsonPublish : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonPublish p req cat).1 = (postPublish cat p.1).1
  jsonConceal : ∀ (p : Nat × Unit) (req : Request) (cat : Catalog),
    (Todo.jsonConceal p req cat).1 = (postConceal cat p.1).1
  missed : ∀ (req : Request) (cat : Catalog), (Todo.missed req cat).1 = cat

/-- One value for every handler in `todoResources`, plus the fallback. -/
theorem handlerCat : HandlerCat where
  listGet := listGet_cat
  listPost := listPost_cat
  itemGet := itemGet_cat
  itemPut := itemPut_cat
  itemDelete := itemDelete_cat
  tagGet := tagGet_cat
  tagPost := tagPost_cat
  tagDelete := tagDelete_cat
  jsonListGet := jsonListGet_cat
  jsonListPost := jsonListPost_cat
  jsonItemGet := jsonItemGet_cat
  jsonItemPut := jsonItemPut_cat
  jsonItemDelete := jsonItemDelete_cat
  jsonTagGet := jsonTagGet_cat
  jsonTagPost := jsonTagPost_cat
  jsonTagDelete := jsonTagDelete_cat
  jsonSignUp := jsonSignUp_cat
  jsonSignIn := jsonSignIn_cat
  jsonPrivateGet := jsonPrivateGet_cat
  jsonPrivatePost := jsonPrivatePost_cat
  jsonPrivatePut := jsonPrivatePut_cat
  jsonPrivateDelete := jsonPrivateDelete_cat
  jsonPublish := jsonPublish_cat
  jsonConceal := jsonConceal_cat
  missed := missed_cat

end Todo
