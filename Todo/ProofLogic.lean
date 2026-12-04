/-
Theorems for the todo commands.

A command assigns an expression, or chooses which command a decoded value
runs. The rows that expression denotes are `Todo.ProofDb`. `postPublish` and
`postConceal` move one item between that user's private list and the public
list. This file does not see requests, responses, or `todo.step`.
-/

import Todo.Logic
import Todo.ProofDb

namespace Todo

open Web
open Web.Rel

theorem postTodos_eq (cat : Catalog) (rows : List (Nat × Task)) (title : String)
    (h : readTodos cat = some rows) :
    postTodos cat title = saved cat rows (postedRows rows title) := by
  unfold postTodos storeTodos Catalog.assign Catalog.assignFrom saved
  have hr : Catalog.readList cat rowCodec todosName = rows :=
    Catalog.readList_of_read cat rowCodec todosName (by simpa [readTodos] using h)
  rw [hr, post_eval cat rows title h]

theorem read_postTodos (cat : Catalog) (rows : List (Nat × Task)) (title : String)
    (h : readTodos cat = some rows) :
    readTodos (postTodos cat title) = some (postedRows rows title) := by
  rw [postTodos_eq cat rows title h]
  exact read_saved cat rows (postedRows rows title) h
    (postedRows_nodup rows title)

theorem readTags_postTodos (cat : Catalog) (title : String) :
    readTags (postTodos cat title) = readTags cat := by
  unfold postTodos
  exact readTags_storeTodos cat (addQuery todosRel title)

theorem markTodo_eq (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) :
    markTodo cat i = saved cat rows (markedRows i rows) := by
  unfold markTodo storeTodos Catalog.assign Catalog.assignFrom saved
  have hr : Catalog.readList cat rowCodec todosName = rows :=
    Catalog.readList_of_read cat rowCodec todosName (by simpa [readTodos] using h)
  rw [hr, mark_eval cat rows i h]
  unfold markedRows
  rfl

theorem read_markTodo (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) :
    readTodos (markTodo cat i) = some (markedRows i rows) := by
  rw [markTodo_eq cat rows i h]
  exact read_saved cat rows (markedRows i rows) h
    (markedRows_nodup i rows (read_nodup cat rows h))

theorem readTags_markTodo (cat : Catalog) (i : Nat) :
    readTags (markTodo cat i) = readTags cat := by
  unfold markTodo
  exact readTags_storeTodos cat (markQuery todosRel i)

/-- Marking an unreadable relvar stores nothing: the expression denotes `[]`. -/
theorem markTodo_absent (cat : Catalog) (i : Nat) (h : readTodos cat = none) :
    markTodo cat i = cat := by
  have hlist : Catalog.readList cat rowCodec todosName = [] :=
    Catalog.readList_of_none cat rowCodec todosName (readTodos_read_none cat h)
  have heval : cat.eval (markQuery todosRel i) = [] := by
    simp [todosRel, markQuery, update_rows, relvar_rows, hlist]
  unfold markTodo storeTodos Catalog.assign Catalog.assignFrom
  rw [heval, hlist, Catalog.writeIf_same]

theorem markTodo_idem (i : Nat) (cat : Catalog) :
    markTodo (markTodo cat i) i = markTodo cat i := by
  cases hread : readTodos cat with
  | none =>
    have hstore : markTodo cat i = cat := markTodo_absent cat i hread
    simp [hstore]
  | some rows =>
    have h1 : markTodo cat i = saved cat rows (markedRows i rows) :=
      markTodo_eq cat rows i hread
    rw [h1]
    have hrows : readTodos (saved cat rows (markedRows i rows)) =
        some (markedRows i rows) :=
      read_saved cat rows (markedRows i rows) hread
        (markedRows_nodup i rows (read_nodup cat rows hread))
    rw [markTodo_eq (saved cat rows (markedRows i rows)) (markedRows i rows) i hrows,
      markedRows_idem i rows, saved_same]

theorem deleteTodo_eq (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) :
    deleteTodo cat i =
      savedTags (saved cat rows (deletedRows i rows)) (readTags cat)
        (deletedTags i rows (readTags cat)) := by
  unfold deleteTodo storeTodos storeTagsFrom
  unfold Catalog.assign Catalog.assignFrom saved savedTags
  have hr : Catalog.readList cat rowCodec todosName = rows :=
    Catalog.readList_of_read cat rowCodec todosName (by simpa [readTodos] using h)
  have htags :
      Catalog.readList
        (Catalog.writeIf cat rowCodec todosName rows
          (Catalog.eval Catalog.empty (dropQuery (ofList rows) i)))
        tagCodec tagsName = readTags cat := by
    rw [Catalog.readList_writeIf_ne cat rowCodec todosName tagCodec tagsName rows
      (Catalog.eval Catalog.empty (dropQuery (ofList rows) i)) tags_ne_todos]
    rfl
  simp [hr, drop_eval cat rows i h, htags, dropTagsOf_eval cat rows i h, deletedRows]

theorem read_deleteTodo (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) :
    readTodos (deleteTodo cat i) = some (deletedRows i rows) := by
  rw [deleteTodo_eq cat rows i h, readTodos_savedTags]
  exact read_saved cat rows (deletedRows i rows) h
    (deletedRows_nodup i rows (read_nodup cat rows h))

theorem readTags_deleteTodo (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) :
    readTags (deleteTodo cat i) = deletedTags i rows (readTags cat) := by
  rw [deleteTodo_eq cat rows i h]
  exact readTags_savedTags_eq (saved cat rows (deletedRows i rows)) (readTags cat)
    (deletedTags i rows (readTags cat)) (readTags_saved cat rows (deletedRows i rows))
    (deletedTags_nodup i rows (readTags cat) (readTags_nodup cat))

theorem deleteTodo_miss (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hle : rows.length ≤ i) :
    deleteTodo cat i = cat := by
  rw [deleteTodo_eq cat rows i h, deletedRows_miss i rows hi hle,
    deletedTags_miss i rows (readTags cat) hi hle (readTags_nodup cat),
    saved_same, savedTags_same]

theorem addTag_eq (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (name : String)
    (h : readTodos cat = some rows) :
    addTag cat i name =
      savedTags cat (readTags cat) (addedTags i rows (readTags cat) name) := by
  unfold addTag storeTags
  unfold Catalog.assign Catalog.assignFrom savedTags
  rw [addTag_eval cat rows i name h]
  unfold readTags
  rfl

theorem readTodos_addTag (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : String) (h : readTodos cat = some rows) :
    readTodos (addTag cat i name) = some rows := by
  rw [addTag_eq cat rows i name h, readTodos_savedTags]
  exact h

theorem readTags_addTag (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : String) (h : readTodos cat = some rows) :
    readTags (addTag cat i name) = addedTags i rows (readTags cat) name := by
  rw [addTag_eq cat rows i name h]
  exact readTags_savedTags_eq cat (readTags cat) (addedTags i rows (readTags cat) name) rfl
    (addedTags_nodup i rows (readTags cat) name (readTags_nodup cat))

theorem addTag_kept (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : String) (h : readTodos cat = some rows)
    (htags : addedTags i rows (readTags cat) name = readTags cat) :
    addTag cat i name = cat := by
  rw [addTag_eq cat rows i name h, htags, savedTags_same]

theorem removeTag_eq (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : String) (h : readTodos cat = some rows) :
    removeTag cat i name =
      savedTags cat (readTags cat) (removedTags i rows (readTags cat) name) := by
  unfold removeTag storeTags
  unfold Catalog.assign Catalog.assignFrom savedTags
  rw [removeTag_eval cat rows i name h]
  unfold readTags
  rfl

theorem readTodos_removeTag (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : String) (h : readTodos cat = some rows) :
    readTodos (removeTag cat i name) = some rows := by
  rw [removeTag_eq cat rows i name h, readTodos_savedTags]
  exact h

theorem readTags_removeTag (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : String) (h : readTodos cat = some rows) :
    readTags (removeTag cat i name) = removedTags i rows (readTags cat) name := by
  rw [removeTag_eq cat rows i name h]
  exact readTags_savedTags_eq cat (readTags cat) (removedTags i rows (readTags cat) name) rfl
    (removedTags_nodup i rows (readTags cat) name (readTags_nodup cat))

theorem removeTag_kept (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : String) (h : readTodos cat = some rows)
    (htags : removedTags i rows (readTags cat) name = readTags cat) :
    removeTag cat i name = cat := by
  rw [removeTag_eq cat rows i name h, htags, savedTags_same]

theorem postTitle_none (cat : Catalog) : postTitle cat none = (cat, .invalid) := by
  unfold postTitle
  rfl

theorem postTitle_some (cat : Catalog) (title : String) :
    postTitle cat (some title) = (postTodos cat title, .accept) := by
  unfold postTitle
  rfl

theorem putTodo_fst (cat : Catalog) (i : Nat) : (putTodo cat i).1 = markTodo cat i := by
  unfold putTodo
  rfl

theorem dropTodo_fst (cat : Catalog) (i : Nat) : (dropTodo cat i).1 = deleteTodo cat i := by
  unfold dropTodo
  rfl

theorem postName_absent (cat : Catalog) (i : Nat) (name : Option String)
    (hf : foundItem i (storedTodos cat) = none) :
    postName cat i name = (cat, .absent) := by
  unfold postName
  simp [hf]

theorem postName_accept (cat : Catalog) (i : Nat) (name : String) {t : Task}
    (hf : foundItem i (storedTodos cat) = some t) :
    postName cat i (some name) = (addTag cat i name, .accept) := by
  unfold postName
  simp [hf]

/-- A tag post keeps the todo rows. A missing item or a missing name writes nothing. -/
theorem postName_rows (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : Option String) (h : readTodos cat = some rows) :
    readTodos (postName cat i name).1 = some rows := by
  cases name with
  | none =>
    unfold postName
    split <;> exact h
  | some s =>
    unfold postName
    split
    · exact h
    · simp [readTodos_addTag cat rows i s h]

theorem dropName_some (cat : Catalog) (i : Nat) (name : String) {t : Task}
    (hf : foundItem i (storedTodos cat) = some t) :
    (dropName cat i (some name)).1 = removeTag cat i name := by
  unfold dropName
  simp [hf]
  split <;> rfl

/-- A tag delete keeps the todo rows. -/
theorem dropName_rows (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (name : Option String) (h : readTodos cat = some rows) :
    readTodos (dropName cat i name).1 = some rows := by
  cases name with
  | none =>
    unfold dropName
    split <;> exact h
  | some s =>
    unfold dropName
    split
    · exact h
    · by_cases hb : readTags (removeTag cat i s) = readTags cat
      · simp [hb, readTodos_removeTag cat rows i s h]
      · simp [hb, readTodos_removeTag cat rows i s h]

theorem readTodos_signUp (cat : Catalog) (name secret : String) :
    readTodos (signUp cat name secret) = readTodos cat :=
  readTodos_storeUsers cat (signUpQuery usersRel name secret)

theorem readTodos_signIn (cat : Catalog) (name secret : String) :
    readTodos (signIn cat name secret) = readTodos cat :=
  readTodos_storeSession cat (signInQuery usersRel sessionRel name secret)

theorem readTags_signUp (cat : Catalog) (name secret : String) :
    readTags (signUp cat name secret) = readTags cat :=
  readTags_storeUsers cat (signUpQuery usersRel name secret)

theorem readTags_signIn (cat : Catalog) (name secret : String) :
    readTags (signIn cat name secret) = readTags cat :=
  readTags_storeSession cat (signInQuery usersRel sessionRel name secret)

/-- Adding a tag keeps every tag that is already stored. -/
theorem postName_keeps_tag (cat : Catalog) (rows : List (Nat × Task))
    (j i : Nat) (body : Option String) (name : String)
    (h : readTodos cat = some rows) (hm : (i, name) ∈ readTags cat) :
    (i, name) ∈ readTags (postName cat j body).1 := by
  cases body with
  | none =>
    unfold postName
    split <;> exact hm
  | some s =>
    cases hf : foundItem j (storedTodos cat) with
    | none =>
      rw [postName_absent cat j (some s) hf]
      exact hm
    | some task =>
      have hstep : (postName cat j (some s)).1 = addTag cat j s := by
        rw [postName_accept cat j s hf]
      rw [hstep, readTags_addTag cat rows j s h]
      exact addedTags_keeps j i s name rows (readTags cat) (readTags_nodup cat) hm

/-- Deleting a different tag, or deleting when the body is not that name, keeps the pair. -/
theorem dropName_keeps_tag (cat : Catalog) (rows : List (Nat × Task))
    (j i : Nat) (body : Option String) (name : String)
    (h : readTodos cat = some rows) (hm : (i, name) ∈ readTags cat)
    (hdiff : ∀ s, body = some s → j ≠ i ∨ s ≠ name) :
    (i, name) ∈ readTags (dropName cat j body).1 := by
  cases body with
  | none =>
    unfold dropName
    split <;> exact hm
  | some s =>
    have hor : j ≠ i ∨ s ≠ name := hdiff s rfl
    cases hf : foundItem j (storedTodos cat) with
    | none =>
      have hpair : dropName cat j (some s) = (cat, .absent) := by
        unfold dropName
        simp [hf]
      rw [hpair]
      exact hm
    | some task =>
      rw [dropName_some cat j s hf, readTags_removeTag cat rows j s h]
      exact removedTags_spares j i s name rows (readTags cat) (readTags_nodup cat) hor hm

/-- Opening an account does not change the todo rows. -/
theorem openAccount_todos (cat : Catalog) (cred : Option (String × String)) :
    readTodos (openAccount cat cred).1 = readTodos cat := by
  cases cred with
  | none =>
    unfold openAccount
    rfl
  | some cred =>
    cases cred with
    | mk name secret =>
      unfold openAccount
      dsimp
      rw [fst_if_same]
      exact readTodos_signUp cat name secret

/-- Opening a session does not change the todo rows. -/
theorem openSession_todos (cat : Catalog) (cred : Option (String × String)) :
    readTodos (openSession cat cred).1 = readTodos cat := by
  unfold openSession
  exact view_pair cred cat (fun name secret => signIn cat name secret) Verdict.invalid
    (fun name secret =>
      match foundUser name secret (readUsers cat) with
      | none => Verdict.absent
      | some _ => Verdict.accept)
    readTodos (fun name secret => readTodos_signIn cat name secret)

/-- Opening an account does not change tags. -/
theorem openAccount_tags (cat : Catalog) (cred : Option (String × String)) :
    readTags (openAccount cat cred).1 = readTags cat := by
  cases cred with
  | none =>
    unfold openAccount
    rfl
  | some cred =>
    cases cred with
    | mk name secret =>
      unfold openAccount
      dsimp
      rw [fst_if_same]
      exact readTags_signUp cat name secret

/-- Opening a session does not change tags. -/
theorem openSession_tags (cat : Catalog) (cred : Option (String × String)) :
    readTags (openSession cat cred).1 = readTags cat := by
  unfold openSession
  exact view_pair cred cat (fun name secret => signIn cat name secret) Verdict.invalid
    (fun name secret =>
      match foundUser name secret (readUsers cat) with
      | none => Verdict.absent
      | some _ => Verdict.accept)
    readTags (fun name secret => readTags_signIn cat name secret)

theorem openAccount_signUp (cat : Catalog) (name secret : String) :
    (openAccount cat (some (name, secret))).1 = signUp cat name secret := by
  unfold openAccount
  dsimp
  exact fst_if_same (readUsers (signUp cat name secret) == readUsers cat)
    (signUp cat name secret) Verdict.taken Verdict.accept

/-- A free name is stored and accepted. -/
theorem openAccount_fresh (cat : Catalog) (name secret : String) (h : readUsers cat = []) :
    openAccount cat (some (name, secret)) = (signUp cat name secret, .accept) := by
  have husers := signUp_fresh cat name secret h
  unfold openAccount
  have hne : ¬ (readUsers (signUp cat name secret) = readUsers cat) := by
    rw [husers, h]
    intro heq
    cases heq
  simp [hne]

/-- A stored name is refused and the accounts stay. -/
theorem openAccount_taken (cat : Catalog) (name secret : String)
    (h : (readUsers cat).any (nameIs name) = true) :
    openAccount cat (some (name, secret)) = (cat, .taken) := by
  have hkept := signUp_kept cat name secret h
  unfold openAccount
  simp [hkept]

/-- A matching account is accepted. The write is `signIn`. -/
theorem openSession_accept (cat : Catalog) (name secret : String)
    (h : readUsers cat = [{ name := name, secret := secret }]) :
    openSession cat (some (name, secret)) = (signIn cat name secret, .accept) := by
  unfold openSession branchPair
  simp [h, foundUser_match name secret]

/-- A check string that does not match is `absent` and writes nothing. -/
theorem openSession_wrong (cat : Catalog) (name secret other : String)
    (husers : readUsers cat = [{ name := name, secret := secret }])
    (hdiff : ¬ other = secret) :
    openSession cat (some (name, other)) = (cat, .absent) := by
  have hkept := signIn_kept_wrong cat name secret other husers hdiff
  unfold openSession branchPair
  simp [hkept, husers, foundUser_miss name secret other hdiff]

/-- An unknown name is `absent` and writes nothing. -/
theorem openSession_empty (cat : Catalog) (name secret : String) (h : readUsers cat = []) :
    openSession cat (some (name, secret)) = (cat, .absent) := by
  have hkept := signIn_kept_empty cat name secret h
  unfold openSession branchPair
  simp [hkept, h, foundUser_nil name secret]

theorem postPrivate_invalid (cat : Catalog) : postPrivate cat none = (cat, .invalid) := by
  unfold postPrivate
  rfl

theorem postPrivate_unsigned (cat : Catalog) (title : String) (h : readSession cat = []) :
    postPrivate cat (some title) = (cat, .unsigned) := by
  unfold postPrivate branch signed
  simp [h]

theorem postPrivate_accept (cat : Catalog) (name title : String) (h : readSession cat = [name]) :
    postPrivate cat (some title) = (addPrivate cat name title, .accept) := by
  unfold postPrivate branch signed
  simp [h]

/-- A private title does not change the public todo rows. -/
theorem postPrivate_todos (cat : Catalog) (title : Option String) :
    readTodos (postPrivate cat title).1 = readTodos cat := by
  cases title with
  | none =>
    unfold postPrivate
    rfl
  | some title =>
    unfold postPrivate
    dsimp
    exact view_option (signed cat) cat (fun name => addPrivate cat name title)
      Verdict.unsigned (fun _ => Verdict.accept) readTodos
      (fun name => readTodos_addPrivate cat name title)

theorem putPrivate_todos (cat : Catalog) (i : Nat) :
    readTodos (putPrivate cat i).1 = readTodos cat := by
  unfold putPrivate
  exact view_option (signed cat) cat (fun name => markPrivate cat name i)
    Verdict.unsigned
    (fun name =>
      match foundPrivate name i (readPrivate cat) with
      | none => Verdict.absent
      | some _ => Verdict.accept)
    readTodos (fun name => readTodos_markPrivate cat name i)

theorem dropPrivate_todos (cat : Catalog) (i : Nat) :
    readTodos (dropPrivate cat i).1 = readTodos cat := by
  unfold dropPrivate
  exact view_option (signed cat) cat (fun name => deletePrivate cat name i)
    Verdict.unsigned
    (fun name =>
      match foundPrivate name i (readPrivate cat) with
      | none => Verdict.absent
      | some _ => Verdict.accept)
    readTodos (fun name => readTodos_deletePrivate cat name i)

/-- A private title does not change public tags. -/
theorem postPrivate_tags (cat : Catalog) (title : Option String) :
    readTags (postPrivate cat title).1 = readTags cat := by
  cases title with
  | none =>
    unfold postPrivate
    rfl
  | some title =>
    unfold postPrivate
    dsimp
    exact view_option (signed cat) cat (fun name => addPrivate cat name title)
      Verdict.unsigned (fun _ => Verdict.accept) readTags
      (fun name => readTags_addPrivate cat name title)

theorem putPrivate_tags (cat : Catalog) (i : Nat) :
    readTags (putPrivate cat i).1 = readTags cat := by
  unfold putPrivate
  exact view_option (signed cat) cat (fun name => markPrivate cat name i)
    Verdict.unsigned
    (fun name =>
      match foundPrivate name i (readPrivate cat) with
      | none => Verdict.absent
      | some _ => Verdict.accept)
    readTags (fun name => readTags_markPrivate cat name i)

theorem dropPrivate_tags (cat : Catalog) (i : Nat) :
    readTags (dropPrivate cat i).1 = readTags cat := by
  unfold dropPrivate
  exact view_option (signed cat) cat (fun name => deletePrivate cat name i)
    Verdict.unsigned
    (fun name =>
      match foundPrivate name i (readPrivate cat) with
      | none => Verdict.absent
      | some _ => Verdict.accept)
    readTags (fun name => readTags_deletePrivate cat name i)

theorem putPrivate_miss (cat : Catalog) (name : String) (i : Nat)
    (hs : readSession cat = [name]) (h : foundPrivate name i (readPrivate cat) = none) :
    putPrivate cat i = (cat, .absent) := by
  have hmiss := markPrivate_miss cat name i h
  unfold putPrivate branch signed
  simp [hs, hmiss, h]

theorem dropPrivate_miss (cat : Catalog) (name : String) (i : Nat)
    (hs : readSession cat = [name]) (h : foundPrivate name i (readPrivate cat) = none) :
    dropPrivate cat i = (cat, .absent) := by
  have hmiss := deletePrivate_miss cat name i h
  unfold dropPrivate branch signed
  simp [hs, hmiss, h]

theorem putPrivate_fst (cat : Catalog) (name : String) (i : Nat)
    (hs : readSession cat = [name]) :
    (putPrivate cat i).1 = markPrivate cat name i := by
  unfold putPrivate branch signed
  simp [hs]

/-- Marking one private item twice leaves the catalog at the first mark. -/
theorem putPrivate_idem (i : Nat) (cat : Catalog) :
    (putPrivate (putPrivate cat i).1 i).1 = (putPrivate cat i).1 := by
  cases hs : readSession cat with
  | nil =>
    unfold putPrivate branch signed
    simp [hs]
  | cons name rest =>
    cases rest with
    | nil =>
      have h1 : (putPrivate cat i).1 = markPrivate cat name i := putPrivate_fst cat name i hs
      rw [h1]
      have hs2 : readSession (markPrivate cat name i) = [name] := by
        rw [readSession_markPrivate, hs]
      rw [putPrivate_fst (markPrivate cat name i) name i hs2, markPrivate_idem]
    | cons _ _ =>
      unfold putPrivate branch signed
      simp [hs]

theorem postPublish_unsigned (cat : Catalog) (i : Nat) (hs : signed cat = none) :
    postPublish cat i = (cat, .unsigned) := by
  unfold postPublish
  simp [hs]

theorem postPublish_fst (cat : Catalog) (name : String) (i : Nat)
    (hs : signed cat = some name) :
    (postPublish cat i).1 = publishPrivate cat name i := by
  unfold postPublish
  simp [hs]

theorem postPublish_miss (cat : Catalog) (name : String) (i : Nat)
    (hs : signed cat = some name) (hf : foundPrivate name i (readPrivate cat) = none) :
    postPublish cat i = (cat, .absent) := by
  have hmiss := publishPrivate_miss cat name i hf
  unfold postPublish
  simp [hs, hmiss, hf]

theorem postPublish_accept (cat : Catalog) (name : String) (i : Nat) (t : Task)
    (hs : signed cat = some name) (hf : foundPrivate name i (readPrivate cat) = some t) :
    postPublish cat i = (publishPrivate cat name i, .accept) := by
  unfold postPublish
  simp [hs, hf]

theorem postConceal_unsigned (cat : Catalog) (i : Nat) (hs : signed cat = none) :
    postConceal cat i = (cat, .unsigned) := by
  unfold postConceal
  simp [hs]

theorem postConceal_fst (cat : Catalog) (name : String) (i : Nat)
    (hs : signed cat = some name) :
    (postConceal cat i).1 = concealPublic cat name i := by
  unfold postConceal
  simp [hs]

theorem postConceal_miss (cat : Catalog) (name : String) (i : Nat)
    (rows : List (Nat × Task)) (hs : signed cat = some name)
    (h : readTodos cat = some rows) (hi : indexed rows) (hf : foundItem i rows = none) :
    postConceal cat i = (cat, .absent) := by
  have hmiss := concealPublic_miss cat name i rows h hi hf
  unfold postConceal storedTodos
  simp [hs, h, hmiss, hf]

theorem postConceal_accept (cat : Catalog) (name : String) (i : Nat) (t : Task)
    (rows : List (Nat × Task)) (hs : signed cat = some name)
    (h : readTodos cat = some rows) (hf : foundItem i rows = some t) :
    postConceal cat i = (concealPublic cat name i, .accept) := by
  unfold postConceal storedTodos
  simp [hs, h, hf]

/-- Concealing the same public id twice leaves the catalog at the first conceal. -/
theorem postConceal_idem (i : Nat) (cat : Catalog) :
    (postConceal (postConceal cat i).1 i).1 = (postConceal cat i).1 := by
  cases hsign : signed cat with
  | none =>
    unfold postConceal
    simp [hsign]
  | some name =>
    have h1 : (postConceal cat i).1 = concealPublic cat name i :=
      postConceal_fst cat name i hsign
    rw [h1]
    have hs2 : signed (concealPublic cat name i) = some name := by
      unfold signed
      rw [readSession_concealPublic]
      exact hsign
    rw [postConceal_fst (concealPublic cat name i) name i hs2]
    cases hread : readTodos cat with
    | none =>
      have hcat : concealPublic cat name i = cat :=
        concealPublic_unreadable cat name i hread
      rw [hcat]
      exact concealPublic_unreadable cat name i hread
    | some rows =>
      have hrows : readTodos (concealPublic cat name i) = some (deletedRows i rows) :=
        readTodos_concealPublic cat rows name i hread
      apply concealPublic_absent (concealPublic cat name i) name i (deletedRows i rows) hrows
      intro p hp
      exact deletedRows_key_absent i rows (read_nodup cat rows hread) p hp

end Todo
