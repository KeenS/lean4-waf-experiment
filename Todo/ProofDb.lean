/-
Theorems for the todo catalog.

Dense indexes, stable ids, query rows, and relvar independence are `Web.Rel`.
Create, read, update, delete, and the gated child step are `Web.Crud`.
What remains is how a task row is marked, deleted, and saved.
Commands are `Todo.ProofLogic`. This file does not see requests, responses,
or `todo.step`.
-/

import Todo.Db

namespace Todo

open Web
open Web.Rel

theorem fst_markAt (i : Nat) (p : Nat × Task) : (markAt i p).1 = p.1 := by
  unfold markAt
  by_cases h : (p.1 == i && !p.2.done) = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem markAt_skip (i : Nat) (p : Nat × Task) (h : p.1 ≠ i ∨ p.2.done = true) :
    markAt i p = p := by
  unfold markAt
  have hcond : (p.1 == i && !p.2.done) = false := by
    cases h with
    | inl hne =>
      rw [(beq_eq_false_iff_ne).mpr hne]
      simp
    | inr hd =>
      rw [hd]
      simp
  have hnot : ¬ ((p.1 == i && !p.2.done) = true) := by
    rw [hcond]
    exact Bool.false_ne_true
  rw [ite_eq_right hnot]

theorem markAt_hit (i : Nat) (p : Nat × Task) (h1 : p.1 = i) (h2 : p.2.done = false) :
    markAt i p = (i, { p.2 with done := true }) := by
  unfold markAt
  have hcond : (p.1 == i && !p.2.done) = true := by
    rw [(beq_iff_eq).mpr h1, h2]
    simp
  rw [ite_eq_left hcond, h1]

/-- Marking keeps the key and the title. Only `done` can change. -/
theorem markAt_title (j : Nat) (p : Nat × Task) :
    (markAt j p).2.title = p.2.title := by
  cases p with
  | mk k t =>
    cases t with
    | mk title done =>
      unfold markAt
      by_cases h : ((k == j && !done) = true)
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]

/-- The image of a row under `markAt` is still that id, with the same title. -/
theorem mark_keeps_title (j : Nat) (i : Nat) (t : Task) :
    markAt j (i, t) = (i, (markAt j (i, t)).2) ∧
      (markAt j (i, t)).2.title = t.title := by
  refine ⟨?_, markAt_title j (i, t)⟩
  apply Prod.ext
  · exact fst_markAt j (i, t)
  · rfl

/-- Marking the open row at `i` stores that title as done. -/
theorem markAt_open (i : Nat) (title : String) :
    markAt i (i, { title := title, done := false }) =
      (i, { title := title, done := true }) := by
  rw [markAt_hit i (i, { title := title, done := false }) rfl rfl]

theorem marked_open_mem (rows : List (Nat × Task)) (i : Nat) (title : String)
    (hm : (i, { title := title, done := false }) ∈ rows) :
    (i, { title := title, done := true }) ∈ rows.map (markAt i) := by
  have hmem := List.mem_map_of_mem (f := markAt i) hm
  rw [markAt_open i title] at hmem
  exact hmem

theorem mark_indexed (rows : List (Nat × Task)) (h : indexed rows) (i : Nat) :
    indexed (rows.map (markAt i)) :=
  indexed_map_fst rows h (markAt i) (fst_markAt i)

theorem one_rows (rows : List (Nat × Task)) (h : indexed rows) (i : Nat) :
    Catalog.eval Catalog.empty (oneQuery (ofList rows) i) =
      if hi : i < rows.length then [rows[i]] else [] :=
  Crud.read_indexed rows h i

theorem foundTask_payload (xs : List (Nat × Task)) :
    foundTask xs = Crud.payload xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem found_indexed (rows : List (Nat × Task)) (h : indexed rows) (i : Nat) :
    foundTask (Catalog.eval Catalog.empty (oneQuery (ofList rows) i)) =
      if hi : i < rows.length then some rows[i].2 else none := by
  rw [foundTask_payload]
  exact Crud.payload_indexed rows h i

theorem add_indexed (rows : List (Nat × Task)) (h : indexed rows) (title : String) :
    indexed (rows ++ [(rows.length, { title := title, done := false })]) :=
  indexed_append rows h { title := title, done := false }

theorem indexed_append_at (rows : List (Nat × Task)) (h : indexed rows) (t : Task) :
    indexed (rows ++ [(rows.length, t)]) :=
  indexed_append rows h t

theorem add_rows (rows : List (Nat × Task)) (h : indexed rows) (title : String) :
    Catalog.eval Catalog.empty (addQuery (ofList rows) title) =
      rows ++ [(rows.length, { title := title, done := false })] :=
  Crud.create_indexed rows h { title := title, done := false }

theorem add_rows_keyed (rows : List (Nat × Task)) (h : keyed rows) (title : String) :
    Catalog.eval Catalog.empty (addQuery (ofList rows) title) =
      rows ++ [(freshKey rows, { title := title, done := false })] :=
  Crud.create_keyed rows h { title := title, done := false }

theorem mark_rows (rows : List (Nat × Task)) (h : indexed rows) (i : Nat) :
    Catalog.eval Catalog.empty (markQuery (ofList rows) i) = rows.map (markAt i) := by
  rw [markQuery, update_indexed rows h (fun p => p.1 == i && !p.2.done) (markAt i)
    (fun a => fst_markAt i a)]
  apply List.map_congr_left
  intro b _
  unfold markAt
  by_cases hc : (b.1 == i && !b.2.done) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem mark_rows_keyed (rows : List (Nat × Task)) (h : keyed rows) (i : Nat) :
    Catalog.eval Catalog.empty (markQuery (ofList rows) i) = rows.map (markAt i) := by
  rw [markQuery, update_keyed rows h (fun p => p.1 == i && !p.2.done) (markAt i)
    (fun a => fst_markAt i a)]
  apply List.map_congr_left
  intro b _
  unfold markAt
  by_cases hc : (b.1 == i && !b.2.done) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem mark_id_miss (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hi : rows.length ≤ i) : rows.map (markAt i) = rows := by
  simpa [List.map_id] using
    List.map_congr_left (f := markAt i) (g := id) (l := rows) fun p hp =>
      markAt_skip i p (Or.inl (by
        have := indexed_mem_fst rows h hp
        omega))

theorem mark_id_done (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hi : i < rows.length) (hd : rows[i].2.done = true) : rows.map (markAt i) = rows := by
  simpa [List.map_id] using
    List.map_congr_left (f := markAt i) (g := id) (l := rows) fun p hp => by
      by_cases hfst : p.1 = i
      · have hpfilt : p ∈ rows.filter (fun q => q.1 == i) := by
          rw [List.mem_filter]
          exact ⟨hp, (beq_iff_eq).mpr hfst⟩
        have hp' : p = rows[i] := filter_mem_eq rows h i hi hpfilt
        exact markAt_skip i p (Or.inr (by rw [hp']; exact hd))
      · exact markAt_skip i p (Or.inl hfst)

theorem drop_rows (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hi : i < rows.length) :
    Catalog.eval Catalog.empty (dropQuery (ofList rows) i) = rows.eraseIdx i :=
  Crud.delete_hit rows h i hi

theorem tasks_drop (rows : List (Nat × Task)) (i : Nat) :
    tasksOf (rows.eraseIdx i) = (tasksOf rows).eraseIdx i := by
  unfold tasksOf
  exact map_snd_eraseIdx i rows

/-- Id `i` is stored and done. -/
def doneAt (rows : List (Nat × Task)) (i : Nat) : Prop :=
  ∃ t, (i, t) ∈ rows ∧ t.done = true

theorem done_lt (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hd : doneAt rows i) : i < rows.length := by
  obtain ⟨_, hmem, _⟩ := hd
  exact indexed_mem_fst rows h hmem

theorem done_append (rows : List (Nat × Task)) (i : Nat) (hd : doneAt rows i)
    (row : Nat × Task) : doneAt (rows ++ [row]) i :=
  atKey_append i (fun t : Task => t.done = true) rows row hd

theorem done_mark (rows : List (Nat × Task)) (i j : Nat) (hd : doneAt rows i) :
    doneAt (rows.map (markAt j)) i := by
  obtain ⟨t, hmem, hdone⟩ := hd
  exact atKey_map i (fun t : Task => t.done = true) rows (markAt j)
    ⟨t, hmem, hdone, markAt_skip j (i, t) (Or.inr hdone)⟩

theorem done_delete (rows : List (Nat × Task)) (i j : Nat) (hne : i ≠ j)
    (hd : doneAt rows i) :
    doneAt (rows.filter (fun p => !(p.1 == j))) i :=
  atKey_filter_ne i j (fun t : Task => t.done = true) rows hne hd

theorem found_singleton (xs : List (Nat × Task)) (t : Task)
    (h : foundTask xs = some t) : ∃ k, xs = [(k, t)] := by
  rw [foundTask_payload] at h
  exact Crud.payload_singleton xs t h

theorem rows_marked (i : Nat) (rows : List (Nat × Task)) :
    ∀ p, p ∈ Catalog.eval Catalog.empty (markQuery (ofList rows) i) →
      p.1 = i → p.2.done = true := by
  intro p hp hi
  rw [markQuery, update_rows, List.mem_eraseDups, List.mem_map] at hp
  obtain ⟨b, _, hb⟩ := hp
  by_cases hc : (b.1 == i && !b.2.done) = true
  · rw [ite_eq_left hc] at hb
    have hand := (Bool.and_eq_true (b.1 == i) (!b.2.done)).mp hc
    have h1 : b.1 = i := (beq_iff_eq).mp hand.1
    have h2 : b.2.done = false := by
      rw [← Bool.not_eq_true' b.2.done]
      exact hand.2
    rw [← hb]
    unfold markAt
    rw [ite_eq_left (by
      rw [Bool.and_eq_true]
      exact ⟨(beq_iff_eq).mpr h1, by rw [Bool.not_eq_true']; exact h2⟩)]
  · rw [ite_eq_right hc] at hb
    have hi' : b.1 = i := by
      rw [← hb] at hi
      exact hi
    have heq : (b.1 == i) = true := (beq_iff_eq).mpr hi'
    have hdone : b.2.done = true := by
      cases hd : b.2.done with
      | true => rfl
      | false =>
        exact False.elim (hc (by
          rw [Bool.and_eq_true]
          exact ⟨heq, by simp [hd]⟩))
    rw [← hb]
    exact hdone

theorem one_in_base (i : Nat) (rows : List (Nat × Task)) :
    ∀ p, p ∈ Catalog.eval Catalog.empty
        (oneQuery (ofList (Catalog.eval Catalog.empty (markQuery (ofList rows) i))) i) →
      p ∈ Catalog.eval Catalog.empty (markQuery (ofList rows) i) ∧ (p.1 == i) = true :=
  fun p hp =>
    (Crud.mem_read_iff
        (Catalog.eval Catalog.empty (markQuery (ofList rows) i))
        (Catalog.eval_nodup Catalog.empty (markQuery (ofList rows) i)) i p).mp hp

theorem init_indexed : indexed ([] : List (Nat × Task)) := indexed_nil

theorem todo_checkpoint_bytes (rows : List (Nat × Task)) :
    loadExact (listCodec rowCodec) (todoCheckpoint rows).data.toList = some rows := by
  rw [todoCheckpoint, List.toList_data_toByteArray, loadExact_save]

theorem saved_same (cat : Catalog) (old : List (Nat × Task)) :
    saved cat old old = cat := by
  unfold saved
  exact Catalog.writeIf_same cat rowCodec todosName old

theorem read_saved (cat : Catalog) (old new : List (Nat × Task))
    (hread : readTodos cat = some old) (hnew : new.Nodup) :
    readTodos (saved cat old new) = some new := by
  unfold readTodos saved at *
  exact Catalog.read_writeIf cat rowCodec todosName old new hread hnew

theorem read_nodup (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) : rows.Nodup :=
  Crud.Relvar.lookup_nodup todosVar cat rows h

theorem tags_ne_todos : ¬ ((tagsName == todosName) = true) := by
  native_decide

theorem todos_ne_tags : ¬ ((todosName == tagsName) = true) := by
  native_decide

theorem readTodos_write_tags (cat : Catalog) (xs : List (Nat × String)) :
    readTodos (Catalog.write cat tagCodec tagsName (ofList xs)) = readTodos cat := by
  unfold readTodos
  rw [Catalog.read_write_ne cat tagCodec tagsName rowCodec todosName (ofList xs) todos_ne_tags]

theorem readTodos_savedTags (cat : Catalog) (old new : List (Nat × String)) :
    readTodos (savedTags cat old new) = readTodos cat := by
  unfold readTodos savedTags
  rw [Catalog.read_writeIf_ne cat tagCodec tagsName rowCodec todosName old new todos_ne_tags]

theorem savedTags_same (cat : Catalog) (old : List (Nat × String)) :
    savedTags cat old old = cat := by
  unfold savedTags
  exact Catalog.writeIf_same cat tagCodec tagsName old

theorem readTags_write_todos (cat : Catalog) (xs : List (Nat × Task)) :
    readTags (Catalog.write cat rowCodec todosName (ofList xs)) = readTags cat := by
  unfold readTags
  exact Catalog.readList_write_ne cat rowCodec todosName tagCodec tagsName (ofList xs) tags_ne_todos

theorem readTags_nodup (cat : Catalog) : (readTags cat).Nodup :=
  Crud.Relvar.rows_nodup tagsVar cat

theorem readTags_write (cat : Catalog) (xs : List (Nat × String)) (h : xs.Nodup) :
    readTags (Catalog.write cat tagCodec tagsName (ofList xs)) = xs := by
  unfold readTags
  exact Catalog.readList_write cat tagCodec tagsName xs h

theorem readTags_saved (cat : Catalog) (old new : List (Nat × Task)) :
    readTags (saved cat old new) = readTags cat := by
  unfold readTags saved
  exact Catalog.readList_writeIf_ne cat rowCodec todosName tagCodec tagsName old new tags_ne_todos

theorem readTags_savedTags_eq (cat : Catalog) (old new : List (Nat × String))
    (hread : readTags cat = old) (hnew : new.Nodup) :
    readTags (savedTags cat old new) = new := by
  unfold readTags savedTags at *
  exact Catalog.readList_writeIf cat tagCodec tagsName old new hread hnew

theorem postedRows_nodup (rows : List (Nat × Task)) (title : String) :
    (postedRows rows title).Nodup := by
  unfold postedRows
  exact Catalog.eval_nodup Catalog.empty (addQuery (ofList rows) title)

theorem postedRows_indexed (rows : List (Nat × Task)) (h : indexed rows) (title : String) :
    indexed (postedRows rows title) :=
  Crud.create_indexed_keeps rows h { title := title, done := false }

theorem postedRows_keyed (rows : List (Nat × Task)) (h : keyed rows) (title : String) :
    keyed (postedRows rows title) :=
  Crud.create_keyed_keeps rows h { title := title, done := false }

theorem singular_hit (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hlt : i < rows.length) :
    Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) i)) = [1] :=
  Crud.singular_hit rows h i hlt

theorem singular_miss (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hle : rows.length ≤ i) :
    Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) i)) = [] :=
  Crud.singular_miss rows h i (Nat.not_lt_of_ge hle)

theorem item_present (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hlt : i < rows.length) :
    ¬ ((Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) i))).isEmpty = true) :=
  Crud.one_present rows h i hlt

theorem item_absent (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hle : rows.length ≤ i) :
    (Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) i))).isEmpty = true :=
  Crud.one_absent rows h i (Nat.not_lt_of_ge hle)

theorem markedRows_rows (rows : List (Nat × Task)) (h : indexed rows) (i : Nat) :
    markedRows i rows = rows.map (markAt i) := by
  unfold markedRows
  exact mark_rows rows h i

theorem markedRows_keyed (rows : List (Nat × Task)) (h : keyed rows) (i : Nat) :
    markedRows i rows = rows.map (markAt i) := by
  unfold markedRows
  exact mark_rows_keyed rows h i

theorem markedRows_nodup (i : Nat) (rows : List (Nat × Task)) (h : rows.Nodup) :
    (markedRows i rows).Nodup := by
  unfold markedRows
  rw [markQuery, update_rows, ofList_rows rows h]
  exact nodup_eraseDups _

theorem markedRows_done (i : Nat) (rows : List (Nat × Task)) (hnd : rows.Nodup)
    (hm : ∀ p ∈ Catalog.eval Catalog.empty (oneQuery (ofList rows) i), p.2.done = true) :
    markedRows i rows = rows := by
  unfold markedRows
  rw [markQuery]
  exact Crud.update_id_of_false rows hnd
    (fun b => b.1 == i && !b.2.done) (markAt i) (fun b hb => by
      by_cases hc : (b.1 == i && !b.2.done) = true
      · have hand := (Bool.and_eq_true (b.1 == i) (!b.2.done)).mp hc
        have hmem : b ∈ Catalog.eval Catalog.empty (oneQuery (ofList rows) i) :=
          (Crud.mem_read_iff rows hnd i b).mpr ⟨hb, hand.1⟩
        have hdone : b.2.done = true := hm b hmem
        have hopen : b.2.done = false := by
          rw [← Bool.not_eq_true' b.2.done]
          exact hand.2
        rw [hopen] at hdone
        exact False.elim (Bool.false_ne_true hdone)
      · exact Bool.eq_false_iff.mpr hc)

theorem deletedRows_nodup (i : Nat) (rows : List (Nat × Task)) (h : rows.Nodup) :
    (deletedRows i rows).Nodup := by
  unfold deletedRows
  rw [dropQuery, delete_rows, ofList_rows rows h]
  exact List.Pairwise.filter _ h

theorem deletedRows_eq (i : Nat) (rows : List (Nat × Task)) (h : keyed rows) :
    deletedRows i rows = rows.filter (fun p => !(p.1 == i)) :=
  Crud.delete_filter rows h i

theorem deletedRows_keyed (i : Nat) (rows : List (Nat × Task)) (h : keyed rows) :
    keyed (deletedRows i rows) :=
  Crud.delete_keeps_keyed rows h i

theorem deletedRows_miss (i : Nat) (rows : List (Nat × Task)) (h : indexed rows)
    (hle : rows.length ≤ i) : deletedRows i rows = rows :=
  Crud.delete_miss rows h i hle

theorem foundItem_some (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hlt : i < rows.length) : foundItem i rows = some rows[i].2 := by
  unfold foundItem
  rw [found_indexed rows h i, dite_eq_left hlt]

theorem foundItem_none (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hle : rows.length ≤ i) : foundItem i rows = none := by
  unfold foundItem
  rw [found_indexed rows h i, dite_eq_right (Nat.not_lt_of_ge hle)]

/-- A unique key that is present is the task `foundItem` returns. -/
theorem foundItem_keyed (rows : List (Nat × Task)) (h : keyed rows)
    (i : Nat) (t : Task) (hm : (i, t) ∈ rows) : foundItem i rows = some t := by
  unfold foundItem
  rw [foundTask_payload]
  exact Crud.payload_keyed rows h i t hm

theorem deletedRows_hit (i : Nat) (rows : List (Nat × Task)) (_h : indexed rows)
    (_hlt : i < rows.length) :
    deletedRows i rows = Catalog.eval Catalog.empty (dropQuery (ofList rows) i) := by
  unfold deletedRows
  rfl

theorem deletedTags_hit (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (h : indexed rows) (hlt : i < rows.length) :
    deletedTags i rows tags = Catalog.eval Catalog.empty (dropTags (ofList tags) i) :=
  Crud.whenOne_hit rows h i hlt (dropTags (ofList tags) i) (ofList tags)

theorem deletedTags_miss (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (h : indexed rows) (hle : rows.length ≤ i) (hnd : tags.Nodup) :
    deletedTags i rows tags = tags :=
  Crud.whenOne_miss_list rows h i (Nat.not_lt_of_ge hle) (dropTags (ofList tags) i) tags hnd

theorem addedTags_hit (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (name : String) (h : indexed rows) (hlt : i < rows.length) :
    addedTags i rows tags name =
      Catalog.eval Catalog.empty (insert (ofList tags) (i, name)) :=
  Crud.whenOne_hit rows h i hlt (insert (ofList tags) (i, name)) (ofList tags)

theorem addedTags_miss (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (name : String) (h : indexed rows) (hle : rows.length ≤ i) (hnd : tags.Nodup) :
    addedTags i rows tags name = tags :=
  Crud.whenOne_miss_list rows h i (Nat.not_lt_of_ge hle)
    (insert (ofList tags) (i, name)) tags hnd

theorem removedTags_hit (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (name : String) (h : indexed rows) (hlt : i < rows.length) :
    removedTags i rows tags name =
      Catalog.eval Catalog.empty
        (delete (ofList tags) (fun p => p.1 == i && p.2 == name)) :=
  Crud.whenOne_hit rows h i hlt
    (delete (ofList tags) (fun p => p.1 == i && p.2 == name)) (ofList tags)

/-- A unique key that is present is the one row `oneQuery` returns. -/
theorem one_keyed (rows : List (Nat × Task)) (h : keyed rows)
    (i : Nat) (t : Task) (hm : (i, t) ∈ rows) :
    Catalog.eval Catalog.empty (oneQuery (ofList rows) i) = [(i, t)] :=
  Crud.read_keyed rows h i t hm

/-- Inserting a name that is not stored puts that pair at the front. -/
theorem addedTags_fresh (i : Nat) (rows : List (Nat × Task))
    (tags : List (Nat × String)) (name : String) (t : Task)
    (hk : keyed rows) (hm : (i, t) ∈ rows) (hnd : tags.Nodup)
    (hfresh : (i, name) ∉ tags) :
    addedTags i rows tags name = (i, name) :: tags :=
  Crud.whenOne_insert_fresh rows hk i t hm tags hnd (i, name) hfresh

/-- An insert keeps a tag that is already stored, whether or not item `j` is one row. -/
theorem addedTags_keeps (j i : Nat) (other name : String)
    (rows : List (Nat × Task)) (tags : List (Nat × String))
    (hnd : tags.Nodup) (hm : (i, name) ∈ tags) :
    (i, name) ∈ addedTags j rows tags other :=
  Crud.whenOne_insert_keeps rows tags j (j, other) (i, name) hnd hm

/-- Deleting one name keeps a different pair. A missing item leaves every tag. -/
theorem removedTags_spares (j i : Nat) (other name : String)
    (rows : List (Nat × Task)) (tags : List (Nat × String))
    (hnd : tags.Nodup) (hdiff : j ≠ i ∨ other ≠ name) (hm : (i, name) ∈ tags) :
    (i, name) ∈ removedTags j rows tags other := by
  unfold removedTags removeTagQuery
  by_cases hempty :
      (Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) j))).isEmpty = true
  · rw [pick_no (singular (oneQuery (ofList rows) j))
        (delete (ofList tags) (fun p => p.1 == j && p.2 == other)) (ofList tags) hempty,
      ofList_rows tags hnd]
    exact hm
  · rw [pick_yes (singular (oneQuery (ofList rows) j))
        (delete (ofList tags) (fun p => p.1 == j && p.2 == other)) (ofList tags) hempty,
      delete_rows, ofList_rows tags hnd, List.mem_filter]
    refine ⟨hm, ?_⟩
    cases hdiff with
    | inl hne =>
      have hb : (i == j) = false := (beq_eq_false_iff_ne).mpr (Ne.symm hne)
      simp [hb]
    | inr hne =>
      have hb : (name == other) = false := (beq_eq_false_iff_ne).mpr (Ne.symm hne)
      simp [hb]

/-- Deleting item `j` keeps a tag of a different id. A missing item leaves every tag. -/
theorem deletedTags_spares (j i : Nat) (name : String)
    (rows : List (Nat × Task)) (tags : List (Nat × String))
    (hnd : tags.Nodup) (hne : j ≠ i) (hm : (i, name) ∈ tags) :
    (i, name) ∈ deletedTags j rows tags :=
  Crud.whenOne_deleteKey_keeps rows tags j i name hnd hne hm

/-- A stored pair is one of the names `tagsFor` lists for that id. -/
theorem tagsFor_mem (i : Nat) (name : String) (tags : List (Nat × String))
    (hm : (i, name) ∈ tags) : name ∈ tagsFor i tags := by
  unfold tagsFor
  exact mem_snd_atKey i name tags hm

/-- Marking the same index twice stores the first result. -/
theorem markedRows_idem (i : Nat) (rows : List (Nat × Task)) :
    markedRows i (markedRows i rows) = markedRows i rows := by
  unfold markedRows
  simp only [markQuery]
  exact Crud.update_idem rows (fun p => p.1 == i && !p.2.done) (markAt i) (fun p hp => by
    by_cases hc : (p.1 == i && !p.2.done) = true
    · have hand := (Bool.and_eq_true (p.1 == i) (!p.2.done)).mp hc
      have hp' : p ∈ Catalog.eval Catalog.empty (markQuery (ofList rows) i) := by
        unfold markQuery
        exact hp
      have hdone : p.2.done = true := rows_marked i rows p hp' ((beq_iff_eq).mp hand.1)
      have hopen : p.2.done = false := by
        rw [← Bool.not_eq_true' p.2.done]
        exact hand.2
      rw [hopen] at hdone
      exact False.elim (Bool.false_ne_true hdone)
    · exact Bool.eq_false_iff.mpr hc)

theorem readTodos_read_none (cat : Catalog) (h : readTodos cat = none) :
    Catalog.read cat rowCodec todosName = none := by
  unfold readTodos at h
  exact Catalog.read_of_rows_none cat rowCodec todosName h

theorem deletedTags_nodup (i : Nat) (rows : List (Nat × Task))
    (tags : List (Nat × String)) (_h : tags.Nodup) : (deletedTags i rows tags).Nodup := by
  unfold deletedTags
  exact Catalog.eval_nodup Catalog.empty (dropTagsOf (ofList rows) (ofList tags) i)

theorem addedTags_nodup (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (name : String) (_h : tags.Nodup) : (addedTags i rows tags name).Nodup := by
  unfold addedTags
  exact Catalog.eval_nodup Catalog.empty (addTagQuery (ofList rows) (ofList tags) i name)

theorem removedTags_nodup (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (name : String) (_h : tags.Nodup) : (removedTags i rows tags name).Nodup := by
  unfold removedTags
  exact Catalog.eval_nodup Catalog.empty
    (removeTagQuery (ofList rows) (ofList tags) i name)


theorem eval_todos (cat : Catalog) (rows : List (Nat × Task))
    (h : readTodos cat = some rows) :
    cat.eval todosRel = rows :=
  Crud.Relvar.query_lookup todosVar cat rows h

theorem eval_tags (cat : Catalog) :
    cat.eval tagsRel = readTags cat :=
  Crud.Relvar.query_rows tagsVar cat

theorem post_eval (cat : Catalog) (rows : List (Nat × Task)) (title : String)
    (h : readTodos cat = some rows) :
    cat.eval (addQuery todosRel title) = postedRows rows title :=
  Crud.create_bridge cat todosRel rows { title := title, done := false }
    (eval_todos cat rows h) (read_nodup cat rows h)

theorem mark_eval (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) :
    cat.eval (markQuery todosRel i) =
      Catalog.eval Catalog.empty (markQuery (ofList rows) i) :=
  Crud.update_bridge cat todosRel rows (fun p => p.1 == i && !p.2.done) (markAt i)
    (eval_todos cat rows h) (read_nodup cat rows h)

theorem drop_eval (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) :
    cat.eval (dropQuery todosRel i) =
      Catalog.eval Catalog.empty (dropQuery (ofList rows) i) :=
  Crud.delete_bridge cat todosRel rows i (eval_todos cat rows h) (read_nodup cat rows h)

theorem dropTags_eval (cat : Catalog) (tags : List (Nat × String)) (i : Nat)
    (htag : cat.eval tagsRel = tags) (hnd : tags.Nodup) :
    cat.eval (dropTags tagsRel i) =
      Catalog.eval Catalog.empty (dropTags (ofList tags) i) :=
  Crud.delete_bridge cat tagsRel tags i htag hnd

theorem insert_tags_eval (cat : Catalog) (i : Nat) (name : String)
    (htag : cat.eval tagsRel = readTags cat) :
    cat.eval (insert tagsRel (i, name)) =
      Catalog.eval Catalog.empty (insert (ofList (readTags cat)) (i, name)) :=
  Crud.insert_bridge cat tagsRel (readTags cat) (i, name) htag (readTags_nodup cat)

theorem remove_tags_eval (cat : Catalog) (i : Nat) (name : String) :
    cat.eval (delete tagsRel (fun p => p.1 == i && p.2 == name)) =
      Catalog.eval Catalog.empty
        (delete (ofList (readTags cat)) (fun p => p.1 == i && p.2 == name)) :=
  Crud.deleteIf_bridge cat tagsRel (readTags cat) (fun p => p.1 == i && p.2 == name)
    (eval_tags cat) (readTags_nodup cat)

theorem dropTagsOf_eval (cat : Catalog) (rows : List (Nat × Task)) (i : Nat)
    (h : readTodos cat = some rows) :
    cat.eval (dropTagsOf todosRel tagsRel i) =
      deletedTags i rows (readTags cat) :=
  Crud.whenOne_delete_bridge cat todosRel rows tagsRel (readTags cat) i
    (eval_todos cat rows h) (read_nodup cat rows h) (eval_tags cat) (readTags_nodup cat)

theorem addTag_eval (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (name : String)
    (h : readTodos cat = some rows) :
    cat.eval (addTagQuery todosRel tagsRel i name) =
      addedTags i rows (readTags cat) name :=
  Crud.whenOne_insert_bridge cat todosRel rows tagsRel (readTags cat) i (i, name)
    (eval_todos cat rows h) (read_nodup cat rows h) (eval_tags cat) (readTags_nodup cat)

theorem removeTag_eval (cat : Catalog) (rows : List (Nat × Task)) (i : Nat) (name : String)
    (h : readTodos cat = some rows) :
    cat.eval
        (removeTagQuery todosRel tagsRel i name) =
      removedTags i rows (readTags cat) name :=
  Crud.whenOne_deleteIf_bridge cat todosRel rows tagsRel (readTags cat) i
    (fun p => p.1 == i && p.2 == name)
    (eval_todos cat rows h) (read_nodup cat rows h) (eval_tags cat) (readTags_nodup cat)

theorem todos_ne_users : ¬ ((todosName == usersName) = true) := by
  native_decide

theorem users_ne_todos : ¬ ((usersName == todosName) = true) := by
  native_decide

theorem tags_ne_users : ¬ ((tagsName == usersName) = true) := by
  native_decide

theorem users_ne_tags : ¬ ((usersName == tagsName) = true) := by
  native_decide

theorem session_ne_todos : ¬ ((sessionName == todosName) = true) := by
  native_decide

theorem todos_ne_session : ¬ ((todosName == sessionName) = true) := by
  native_decide

theorem session_ne_tags : ¬ ((sessionName == tagsName) = true) := by
  native_decide

theorem tags_ne_session : ¬ ((tagsName == sessionName) = true) := by
  native_decide

theorem session_ne_users : ¬ ((sessionName == usersName) = true) := by
  native_decide

theorem users_ne_session : ¬ ((usersName == sessionName) = true) := by
  native_decide

theorem eval_users (cat : Catalog) : cat.eval usersRel = readUsers cat :=
  Crud.Relvar.query_rows usersVar cat

theorem eval_session (cat : Catalog) : cat.eval sessionRel = readSession cat :=
  Crud.Relvar.query_rows sessionVar cat

theorem readUsers_nodup (cat : Catalog) : (readUsers cat).Nodup :=
  Crud.Relvar.rows_nodup usersVar cat

theorem readTodos_storeUsers (cat : Catalog) (q : Query User) :
    readTodos (storeUsers cat q) = readTodos cat :=
  Crud.Relvar.lookup_assign_ne usersVar todosVar cat q todos_ne_users

theorem readTags_storeUsers (cat : Catalog) (q : Query User) :
    readTags (storeUsers cat q) = readTags cat :=
  Crud.Relvar.rows_assign_ne usersVar tagsVar cat q tags_ne_users

theorem readTodos_storeSession (cat : Catalog) (q : Query String) :
    readTodos (storeSession cat q) = readTodos cat :=
  Crud.Relvar.lookup_assign_ne sessionVar todosVar cat q todos_ne_session

theorem readTags_storeSession (cat : Catalog) (q : Query String) :
    readTags (storeSession cat q) = readTags cat :=
  Crud.Relvar.rows_assign_ne sessionVar tagsVar cat q tags_ne_session

theorem readUsers_storeSession (cat : Catalog) (q : Query String) :
    readUsers (storeSession cat q) = readUsers cat :=
  Crud.Relvar.rows_assign_ne sessionVar usersVar cat q users_ne_session

theorem readSession_storeUsers (cat : Catalog) (q : Query User) :
    readSession (storeUsers cat q) = readSession cat :=
  Crud.Relvar.rows_assign_ne usersVar sessionVar cat q session_ne_users

/-- A missing name is one new account at the front. -/
theorem signUp_fresh (cat : Catalog) (name secret : String) (h : readUsers cat = []) :
    readUsers (signUp cat name secret) = [{ name := name, secret := secret }] := by
  have hempty : cat.eval (restrict usersRel (nameIs name)) = [] := by
    rw [restrict_rows, eval_users, h]
    rfl
  have hflag : ¬ ((cat.eval (freeName usersRel name)).isEmpty = true) := by
    unfold freeName
    rw [restrict_rows, count_rows, hempty]
    decide
  have hfresh : { name := name, secret := secret } ∉ cat.eval usersRel := by
    rw [eval_users, h]
    exact List.not_mem_nil
  have heval : cat.eval (signUpQuery usersRel name secret) =
      [{ name := name, secret := secret }] := by
    unfold signUpQuery
    rw [pick_yes _ _ _ hflag, insert_fresh _ _ hfresh, eval_users, h]
  unfold signUp storeUsers readUsers
  rw [Catalog.readList_assign cat userCodec usersName (signUpQuery usersRel name secret)]
  exact heval

/-- A stored name keeps the accounts. -/
theorem signUp_kept (cat : Catalog) (name secret : String)
    (h : (readUsers cat).any (nameIs name) = true) :
    signUp cat name secret = cat := by
  have hmem : (readUsers cat).filter (nameIs name) ≠ [] := by
    obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp h
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hu, heq⟩)
  have hempty : (cat.eval (freeName usersRel name)).isEmpty = true := by
    unfold freeName
    rw [restrict_rows, count_rows, restrict_rows, eval_users]
    have hk : ((readUsers cat).filter (nameIs name)).length ≠ 0 := by
      intro hz
      exact hmem (List.eq_nil_of_length_eq_zero hz)
    have hzero : ((((readUsers cat).filter (nameIs name)).length == 0) = false) :=
      (beq_eq_false_iff_ne).mpr hk
    simp [hzero]
  unfold signUp storeUsers
  apply Catalog.assign_same
  unfold signUpQuery
  rw [pick_no _ _ _ hempty, eval_users]
  rfl

theorem foundUser_nil (name secret : String) : foundUser name secret [] = none := by
  unfold foundUser
  rw [restrict_rows, ofList_rows [] (by simp)]
  rfl

theorem foundUser_match (name secret : String) :
    foundUser name secret [{ name := name, secret := secret }] =
      some { name := name, secret := secret } := by
  have heval : Catalog.eval Catalog.empty
      (restrict (ofList [{ name := name, secret := secret }]) (credential name secret)) =
      [{ name := name, secret := secret }] := by
    rw [restrict_rows, ofList_rows _ (by simp)]
    simp [credential]
  unfold foundUser
  rw [heval]

theorem foundUser_miss (name secret other : String) (h : ¬ other = secret) :
    foundUser name other [{ name := name, secret := secret }] = none := by
  have hsec : (secret == other) = false := (beq_eq_false_iff_ne).mpr (Ne.symm h)
  have heval : Catalog.eval Catalog.empty
      (restrict (ofList [{ name := name, secret := secret }]) (credential name other)) = [] := by
    rw [restrict_rows, ofList_rows _ (by simp)]
    simp [credential, hsec]
  unfold foundUser
  rw [heval]

/-- A matching account replaces the session with that name. -/
theorem signIn_session (cat : Catalog) (name secret : String)
    (h : readUsers cat = [{ name := name, secret := secret }]) :
    readSession (signIn cat name secret) = [name] := by
  have hflag : ¬ ((cat.eval (singular (restrict usersRel (credential name secret)))).isEmpty =
      true) := by
    unfold singular
    rw [restrict_rows, count_rows, restrict_rows, eval_users, h]
    simp [credential]
  have hdel : cat.eval (delete sessionRel (fun _ => true)) = [] := by
    rw [delete_rows, eval_session]
    simp
  have hfresh : name ∉ cat.eval (delete sessionRel (fun _ => true)) := by
    rw [hdel]
    exact List.not_mem_nil
  have heval : cat.eval (signInQuery usersRel sessionRel name secret) = [name] := by
    unfold signInQuery
    rw [pick_yes _ _ _ hflag, insert_fresh _ _ hfresh, hdel]
  unfold signIn storeSession readSession
  rw [Catalog.readList_assign cat stringCodec sessionName
    (signInQuery usersRel sessionRel name secret)]
  exact heval

theorem readUsers_signIn (cat : Catalog) (name secret : String) :
    readUsers (signIn cat name secret) = readUsers cat :=
  readUsers_storeSession cat (signInQuery usersRel sessionRel name secret)

/-- A check string that does not match leaves the catalog. -/
theorem signIn_kept_wrong (cat : Catalog) (name secret other : String)
    (husers : readUsers cat = [{ name := name, secret := secret }])
    (hdiff : ¬ other = secret) : signIn cat name other = cat := by
  have hsec : (secret == other) = false := (beq_eq_false_iff_ne).mpr (Ne.symm hdiff)
  have hempty : cat.eval (restrict usersRel (credential name other)) = [] := by
    rw [restrict_rows, eval_users, husers]
    simp [credential, hsec]
  have hflag : (cat.eval (singular (restrict usersRel (credential name other)))).isEmpty =
      true := by
    unfold singular
    rw [restrict_rows, count_rows, hempty]
    decide
  unfold signIn storeSession
  apply Catalog.assign_same
  unfold signInQuery
  rw [pick_no _ _ _ hflag, eval_session]
  rfl

/-- An unknown name leaves the catalog. -/
theorem signIn_kept_empty (cat : Catalog) (name secret : String) (h : readUsers cat = []) :
    signIn cat name secret = cat := by
  have hempty : cat.eval (restrict usersRel (credential name secret)) = [] := by
    rw [restrict_rows, eval_users, h]
    rfl
  have hflag : (cat.eval (singular (restrict usersRel (credential name secret)))).isEmpty =
      true := by
    unfold singular
    rw [restrict_rows, count_rows, hempty]
    decide
  unfold signIn storeSession
  apply Catalog.assign_same
  unfold signInQuery
  rw [pick_no _ _ _ hflag, eval_session]
  rfl

theorem private_ne_todos : ¬ ((privateName == todosName) = true) := by
  native_decide

theorem todos_ne_private : ¬ ((todosName == privateName) = true) := by
  native_decide

theorem private_ne_tags : ¬ ((privateName == tagsName) = true) := by
  native_decide

theorem tags_ne_private : ¬ ((tagsName == privateName) = true) := by
  native_decide

theorem private_ne_users : ¬ ((privateName == usersName) = true) := by
  native_decide

theorem users_ne_private : ¬ ((usersName == privateName) = true) := by
  native_decide

theorem private_ne_session : ¬ ((privateName == sessionName) = true) := by
  native_decide

theorem session_ne_private : ¬ ((sessionName == privateName) = true) := by
  native_decide

theorem eval_private (cat : Catalog) : cat.eval privateRel = readPrivate cat :=
  Crud.Relvar.query_rows privateVar cat

theorem readPrivate_nodup (cat : Catalog) : (readPrivate cat).Nodup :=
  Crud.Relvar.rows_nodup privateVar cat

theorem readPrivate_store (cat : Catalog) (q : Query (Nat × (String × Task))) :
    readPrivate (storePrivate cat q) = cat.eval q :=
  Crud.Relvar.rows_assign privateVar cat q

theorem readTodos_storePrivate (cat : Catalog) (q : Query (Nat × (String × Task))) :
    readTodos (storePrivate cat q) = readTodos cat :=
  Crud.Relvar.lookup_assign_ne privateVar todosVar cat q todos_ne_private

theorem readTags_storePrivate (cat : Catalog) (q : Query (Nat × (String × Task))) :
    readTags (storePrivate cat q) = readTags cat :=
  Crud.Relvar.rows_assign_ne privateVar tagsVar cat q tags_ne_private

theorem readUsers_storePrivate (cat : Catalog) (q : Query (Nat × (String × Task))) :
    readUsers (storePrivate cat q) = readUsers cat :=
  Crud.Relvar.rows_assign_ne privateVar usersVar cat q users_ne_private

theorem readSession_storePrivate (cat : Catalog) (q : Query (Nat × (String × Task))) :
    readSession (storePrivate cat q) = readSession cat :=
  Crud.Relvar.rows_assign_ne privateVar sessionVar cat q session_ne_private

theorem readTodos_addPrivate (cat : Catalog) (name title : String) :
    readTodos (addPrivate cat name title) = readTodos cat := by
  unfold addPrivate
  exact readTodos_storePrivate cat (addPrivateQuery privateRel name title)

theorem readTodos_markPrivate (cat : Catalog) (name : String) (i : Nat) :
    readTodos (markPrivate cat name i) = readTodos cat := by
  unfold markPrivate
  exact readTodos_storePrivate cat (markPrivateQuery privateRel name i)

theorem readTodos_deletePrivate (cat : Catalog) (name : String) (i : Nat) :
    readTodos (deletePrivate cat name i) = readTodos cat := by
  unfold deletePrivate
  exact readTodos_storePrivate cat (dropPrivateQuery privateRel name i)

theorem readTags_addPrivate (cat : Catalog) (name title : String) :
    readTags (addPrivate cat name title) = readTags cat := by
  unfold addPrivate
  exact readTags_storePrivate cat (addPrivateQuery privateRel name title)

theorem readTags_markPrivate (cat : Catalog) (name : String) (i : Nat) :
    readTags (markPrivate cat name i) = readTags cat := by
  unfold markPrivate
  exact readTags_storePrivate cat (markPrivateQuery privateRel name i)

theorem readTags_deletePrivate (cat : Catalog) (name : String) (i : Nat) :
    readTags (deletePrivate cat name i) = readTags cat := by
  unfold deletePrivate
  exact readTags_storePrivate cat (dropPrivateQuery privateRel name i)

theorem readSession_markPrivate (cat : Catalog) (name : String) (i : Nat) :
    readSession (markPrivate cat name i) = readSession cat := by
  unfold markPrivate
  exact readSession_storePrivate cat (markPrivateQuery privateRel name i)

theorem readSession_addPrivate (cat : Catalog) (name title : String) :
    readSession (addPrivate cat name title) = readSession cat := by
  unfold addPrivate
  exact readSession_storePrivate cat (addPrivateQuery privateRel name title)

theorem readPrivate_add (cat : Catalog) (name title : String) :
    readPrivate (addPrivate cat name title) =
      cat.eval (addPrivateQuery privateRel name title) := by
  unfold addPrivate
  exact readPrivate_store cat (addPrivateQuery privateRel name title)

theorem readPrivate_mark (cat : Catalog) (name : String) (i : Nat) :
    readPrivate (markPrivate cat name i) =
      cat.eval (markPrivateQuery privateRel name i) := by
  unfold markPrivate
  exact readPrivate_store cat (markPrivateQuery privateRel name i)

/-- One new row: the owner's current count, then that owner's open task. -/
theorem addPrivate_eval (cat : Catalog) (name title : String) :
    cat.eval (addPrivateQuery privateRel name title) =
      ((readPrivate cat) ++
        [(((readPrivate cat).filter (ownerIs name)).length,
          (name, ({ title := title, done := false } : Task)))]).eraseDups := by
  unfold addPrivateQuery
  rw [union_rows, extend_rows, count_rows, restrict_rows, eval_private]
  simp

/-- The first private row of `name` is index 0. -/
theorem addPrivate_fresh (cat : Catalog) (name title : String) (h : readPrivate cat = []) :
    readPrivate (addPrivate cat name title) =
      [(0, (name, { title := title, done := false }))] := by
  rw [readPrivate_add, addPrivate_eval, h, List.nil_append]
  exact eraseDups_eq_self (by simp)

theorem mine_fresh (name title : String) :
    mine name [(0, (name, { title := title, done := false }))] =
      [(0, { title := title, done := false })] := by
  unfold mine ownerIs
  simp

theorem mine_erase_other (rows : List (Nat × (String × Task))) (new : Nat × (String × Task))
    (bob : String) (hnd : rows.Nodup) (howner : ownerIs bob new = false) :
    mine bob ((rows ++ [new]).eraseDups) = mine bob rows := by
  rw [List.eraseDups_append, eraseDups_eq_self hnd]
  by_cases hmem : new ∈ rows
  · have hrem : ([new].removeAll rows) = [] := by
      rw [List.cons_removeAll, List.nil_removeAll]
      simp [hmem]
    simp [mine, hrem]
  · have hrem : ([new].removeAll rows) = [new] := by
      rw [List.cons_removeAll, List.nil_removeAll]
      simp [hmem]
    have hneg : ¬ (ownerIs bob new = true) := by
      rw [howner]
      exact Bool.false_ne_true
    rw [hrem, eraseDups_eq_self (by simp : [new].Nodup)]
    unfold mine
    rw [List.filter_append, List.filter_cons_of_neg hneg, List.filter_nil,
      List.append_nil]

/-- Adding `ada`'s row leaves `bob`'s rows when the names differ. -/
theorem mine_add_other (cat : Catalog) (ada bob title : String) (h : ¬ ada = bob) :
    mine bob (readPrivate (addPrivate cat ada title)) = mine bob (readPrivate cat) := by
  have howner : ownerIs bob
      (((readPrivate cat).filter (ownerIs ada)).length,
        (ada, ({ title := title, done := false } : Task))) = false := by
    unfold ownerIs
    simp [(beq_eq_false_iff_ne).mpr h]
  rw [readPrivate_add, addPrivate_eval]
  exact mine_erase_other (readPrivate cat)
    (((readPrivate cat).filter (ownerIs ada)).length,
      (ada, ({ title := title, done := false } : Task))) bob
    (readPrivate_nodup cat) howner

theorem foundPrivate_nil (name : String) (i : Nat) : foundPrivate name i [] = none := by
  unfold foundPrivate
  rw [restrict_rows, ofList_rows [] (by simp)]
  rfl

theorem privateOpen_mark (name : String) (i : Nat) (p : Nat × (String × Task)) :
    privateOpen name i (markPrivateAt name i p) = false := by
  unfold markPrivateAt
  split
  · next hopen =>
    obtain ⟨hab, _⟩ := (Bool.and_eq_true _ _).mp hopen
    obtain ⟨hname, hidx⟩ := (Bool.and_eq_true _ _).mp hab
    unfold privateOpen owned
    simp [hname, hidx]
  · next hopen =>
    exact Bool.eq_false_iff.mpr hopen

theorem map_private_id (name : String) (i : Nat) (rows : List (Nat × (String × Task)))
    (hclosed : ∀ p ∈ rows, privateOpen name i p = false) :
    rows.map (fun b => if privateOpen name i b then markPrivateAt name i b else b) = rows :=
  map_ite_id rows (privateOpen name i) (markPrivateAt name i) hclosed

theorem map_private_closed (name : String) (i : Nat) (rows : List (Nat × (String × Task))) :
    ∀ p ∈ rows.map fun b => if privateOpen name i b then markPrivateAt name i b else b,
      privateOpen name i p = false :=
  mem_map_ite_false rows (privateOpen name i) (markPrivateAt name i)
    (fun b _ => privateOpen_mark name i b)

theorem mark_closed_rows (name : String) (i : Nat) (rows : List (Nat × (String × Task)))
    (hnd : rows.Nodup) (hclosed : ∀ p ∈ rows, privateOpen name i p = false) :
    Catalog.eval Catalog.empty (markPrivateQuery (ofList rows) name i) = rows := by
  have hmap := map_private_id name i rows hclosed
  unfold markPrivateQuery
  by_cases hflag : (Catalog.eval Catalog.empty
      (singular (restrict (ofList rows) (owned name i)))).isEmpty = true
  · rw [pick_no _ _ _ hflag, ofList_rows rows hnd]
  · rw [pick_yes _ _ _ hflag]
    have hnodup : ((Catalog.eval Catalog.empty (ofList rows)).map
        (fun b => if privateOpen name i b then markPrivateAt name i b else b)).Nodup := by
      rw [ofList_rows rows hnd, hmap]
      exact hnd
    rw [update_nodup _ _ _ hnodup, ofList_rows rows hnd, hmap]

theorem markPrivate_eval (cat : Catalog) (name : String) (i : Nat) :
    cat.eval (markPrivateQuery privateRel name i) =
      Catalog.eval Catalog.empty
        (markPrivateQuery (ofList (readPrivate cat)) name i) := by
  unfold markPrivateQuery
  simp [pick_rows, singular_rows, restrict_rows, update_rows, eval_private,
    ofList_rows (readPrivate cat) (readPrivate_nodup cat)]

theorem singular_private_empty (cat : Catalog) (name : String) (i : Nat)
    (h : foundPrivate name i (readPrivate cat) = none) :
    (cat.eval (singular (restrict privateRel (owned name i)))).isEmpty = true := by
  unfold foundPrivate at h
  rw [restrict_rows, ofList_rows (readPrivate cat) (readPrivate_nodup cat)] at h
  unfold singular
  rw [restrict_rows, count_rows, restrict_rows, eval_private]
  cases hf : (readPrivate cat).filter (owned name i) with
  | nil =>
    simp
  | cons a as =>
    cases as with
    | nil =>
      simp [hf] at h
    | cons b bs =>
      simp

/-- A missing or repeated private item writes nothing. -/
theorem markPrivate_miss (cat : Catalog) (name : String) (i : Nat)
    (h : foundPrivate name i (readPrivate cat) = none) :
    markPrivate cat name i = cat := by
  have hempty := singular_private_empty cat name i h
  unfold markPrivate storePrivate
  apply Catalog.assign_same
  unfold markPrivateQuery
  rw [pick_no _ _ _ hempty]
  exact eval_private cat

theorem deletePrivate_miss (cat : Catalog) (name : String) (i : Nat)
    (h : foundPrivate name i (readPrivate cat) = none) :
    deletePrivate cat name i = cat := by
  have hempty := singular_private_empty cat name i h
  unfold deletePrivate storePrivate
  apply Catalog.assign_same
  unfold dropPrivateQuery
  rw [pick_no _ _ _ hempty]
  exact eval_private cat

/-- Marking the same private item twice stores the first result. -/
theorem markPrivate_idem (name : String) (i : Nat) (cat : Catalog) :
    markPrivate (markPrivate cat name i) name i = markPrivate cat name i := by
  by_cases hflag : (cat.eval (singular (restrict privateRel (owned name i)))).isEmpty = true
  · have h1 : markPrivate cat name i = cat := by
      unfold markPrivate storePrivate
      apply Catalog.assign_same
      unfold markPrivateQuery
      rw [pick_no _ _ _ hflag]
      exact eval_private cat
    simp [h1]
  · have hstored : ∀ p ∈ readPrivate (markPrivate cat name i), privateOpen name i p = false := by
      intro p hp
      rw [readPrivate_mark] at hp
      unfold markPrivateQuery at hp
      rw [pick_yes _ _ _ hflag] at hp
      rw [update_rows, eval_private] at hp
      exact map_private_closed name i (readPrivate cat) p (List.mem_eraseDups.mp hp)
    have hclosed := mark_closed_rows name i (readPrivate (markPrivate cat name i))
      (readPrivate_nodup _) hstored
    show storePrivate (markPrivate cat name i) (markPrivateQuery privateRel name i) =
      markPrivate cat name i
    unfold storePrivate
    apply Catalog.assign_same
    rw [markPrivate_eval (markPrivate cat name i) name i, hclosed]
    unfold readPrivate
    rfl

theorem readTags_storeTodos (cat : Catalog) (q : Query (Nat × Task)) :
    readTags (storeTodos cat q) = readTags cat :=
  Crud.Relvar.rows_assign_ne todosVar tagsVar cat q tags_ne_todos

theorem readSession_storeTodos (cat : Catalog) (q : Query (Nat × Task)) :
    readSession (storeTodos cat q) = readSession cat :=
  Crud.Relvar.rows_assign_ne todosVar sessionVar cat q session_ne_todos

theorem readUsers_storeTodos (cat : Catalog) (q : Query (Nat × Task)) :
    readUsers (storeTodos cat q) = readUsers cat :=
  Crud.Relvar.rows_assign_ne todosVar usersVar cat q users_ne_todos

theorem readPrivate_storeTodos (cat : Catalog) (q : Query (Nat × Task)) :
    readPrivate (storeTodos cat q) = readPrivate cat :=
  Crud.Relvar.rows_assign_ne todosVar privateVar cat q private_ne_todos

theorem readTodos_storeTagsFrom (base cat : Catalog) (q : Query (Nat × String)) :
    readTodos (storeTagsFrom base cat q) = readTodos cat :=
  Crud.Relvar.lookup_assignFrom_ne tagsVar todosVar base cat q todos_ne_tags

theorem readPrivate_storeTagsFrom (base cat : Catalog) (q : Query (Nat × String)) :
    readPrivate (storeTagsFrom base cat q) = readPrivate cat :=
  Crud.Relvar.rows_assignFrom_ne tagsVar privateVar base cat q private_ne_tags

theorem readSession_storeTagsFrom (base cat : Catalog) (q : Query (Nat × String)) :
    readSession (storeTagsFrom base cat q) = readSession cat :=
  Crud.Relvar.rows_assignFrom_ne tagsVar sessionVar base cat q session_ne_tags

theorem publish_eval (cat : Catalog) (rows : List (Nat × Task)) (name : String) (i : Nat)
    (h : readTodos cat = some rows) :
    cat.eval (publishQuery todosRel privateRel name i) =
      publishedRows rows (readPrivate cat) name i := by
  unfold publishedRows publishQuery
  simp [pick_rows, singular_rows, publishRow, join_rows, atFresh_rows, ownedTask,
    project_rows, restrict_rows, union_rows, eval_todos cat rows h, eval_private,
    ofList_rows rows (read_nodup cat rows h),
    ofList_rows (readPrivate cat) (readPrivate_nodup cat)]

theorem readTodos_publishStore (cat : Catalog) (rows : List (Nat × Task))
    (name : String) (i : Nat) (h : readTodos cat = some rows) :
    readTodos (storeTodos cat (publishQuery todosRel privateRel name i)) =
      some (publishedRows rows (readPrivate cat) name i) := by
  unfold readTodos storeTodos
  rw [Catalog.read_assign_of_some cat rowCodec todosName
      (publishQuery todosRel privateRel name i) (by simpa [readTodos] using h),
    publish_eval cat rows name i h]

/-- Publishing writes the public rows, then the private delete. Public rows stay the published ones. -/
theorem readTodos_publishPrivate (cat : Catalog) (rows : List (Nat × Task))
    (name : String) (i : Nat) (h : readTodos cat = some rows) :
    readTodos (publishPrivate cat name i) =
      some (publishedRows rows (readPrivate cat) name i) := by
  unfold publishPrivate
  rw [readTodos_storePrivate,
    readTodos_publishStore cat rows name i h]

theorem readTags_publishPrivate (cat : Catalog) (name : String) (i : Nat) :
    readTags (publishPrivate cat name i) = readTags cat := by
  unfold publishPrivate
  rw [readTags_storePrivate, readTags_storeTodos]

theorem readSession_publishPrivate (cat : Catalog) (name : String) (i : Nat) :
    readSession (publishPrivate cat name i) = readSession cat := by
  unfold publishPrivate
  rw [readSession_storePrivate, readSession_storeTodos]

theorem publishedRows_nodup (rows : List (Nat × Task))
    (priv : List (Nat × (String × Task))) (name : String) (i : Nat) :
    (publishedRows rows priv name i).Nodup := by
  unfold publishedRows
  exact Catalog.eval_nodup Catalog.empty (publishQuery (ofList rows) (ofList priv) name i)

theorem publishedRows_miss (rows : List (Nat × Task))
    (priv : List (Nat × (String × Task))) (name : String) (i : Nat)
    (hnd : rows.Nodup) (hp : priv.Nodup) (hf : foundPrivate name i priv = none) :
    publishedRows rows priv name i = rows := by
  have hempty : (Catalog.eval Catalog.empty
      (singular (restrict (ofList priv) (owned name i)))).isEmpty = true := by
    unfold foundPrivate at hf
    rw [restrict_rows, ofList_rows priv hp] at hf
    unfold singular
    rw [restrict_rows, count_rows, restrict_rows, ofList_rows priv hp]
    cases hfilter : priv.filter (owned name i) with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp [hfilter] at hf
      | cons b bs => simp
  unfold publishedRows publishQuery
  rw [pick_no _ _ _ hempty, ofList_rows rows hnd]

theorem publishedRows_hit_keyed (rows : List (Nat × Task))
    (priv : List (Nat × (String × Task))) (name : String) (i : Nat) (t : Task)
    (h : keyed rows) (hp : priv.Nodup) (hf : foundPrivate name i priv = some t) :
    publishedRows rows priv name i = rows ++ [(freshKey rows, t)] := by
  have hrest : Catalog.eval Catalog.empty (restrict (ofList priv) (owned name i)) =
      priv.filter (owned name i) := by
    rw [restrict_rows, ofList_rows priv hp]
  have hrow : priv.filter (owned name i) = [(i, (name, t))] := by
    cases hfilter : priv.filter (owned name i) with
    | nil =>
      unfold foundPrivate at hf
      rw [hrest, hfilter] at hf
      simp at hf
    | cons a as =>
      cases as with
      | cons b bs =>
        unfold foundPrivate at hf
        rw [hrest, hfilter] at hf
        simp at hf
      | nil =>
        have howned : owned name i a = true := by
          have hmem : a ∈ priv.filter (owned name i) := by simp [hfilter]
          exact (List.mem_filter.mp hmem).2
        unfold owned at howned
        obtain ⟨hname, hidx⟩ := (Bool.and_eq_true _ _).mp howned
        have hname' : a.2.1 = name := (beq_iff_eq).mp hname
        have hidx' : a.1 = i := (beq_iff_eq).mp hidx
        unfold foundPrivate at hf
        rw [hrest, hfilter] at hf
        cases a with
        | mk k rest =>
          cases rest with
          | mk owner task =>
            simp at hf
            have hk : k = i := hidx'
            have howner : owner = name := hname'
            simp [hf, hk, howner]
  have htask : Catalog.eval Catalog.empty (ownedTask (ofList priv) name i) = [t] := by
    unfold ownedTask
    have hpj := project_singleton (restrict (ofList priv) (owned name i)) taskOfRow
      (i, (name, t)) (by rw [hrest, hrow])
    simpa [taskOfRow] using hpj
  have hjoin : Catalog.eval Catalog.empty
      (publishRow (ofList rows) (ofList priv) name i) = [(freshKey rows, t)] := by
    unfold publishRow
    have hkey : Catalog.eval Catalog.empty (atFresh (ofList rows)) = [freshKey rows] := by
      rw [atFresh_rows, ofList_rows rows (keyed_nodup rows h)]
    exact join_singleton (atFresh (ofList rows)) (ownedTask (ofList priv) name i)
      (freshKey rows) t (fun _ _ => true) hkey htask (by simp)
  unfold publishedRows publishQuery
  rw [pick_singular_one (restrict (ofList priv) (owned name i)) (i, (name, t))
      (union (ofList rows) (publishRow (ofList rows) (ofList priv) name i))
      (ofList rows) (by rw [hrest, hrow])]
  exact union_keyed_row rows h (publishRow (ofList rows) (ofList priv) name i) t hjoin

theorem publishedRows_hit (rows : List (Nat × Task))
    (priv : List (Nat × (String × Task))) (name : String) (i : Nat) (t : Task)
    (h : indexed rows) (hp : priv.Nodup) (hf : foundPrivate name i priv = some t) :
    publishedRows rows priv name i = rows ++ [(rows.length, t)] := by
  rw [publishedRows_hit_keyed rows priv name i t (indexed_keyed rows h) hp hf,
    freshKey_indexed rows h]

theorem publishedRows_indexed (rows : List (Nat × Task))
    (priv : List (Nat × (String × Task))) (name : String) (i : Nat)
    (h : indexed rows) (hp : priv.Nodup) :
    indexed (publishedRows rows priv name i) := by
  cases hf : foundPrivate name i priv with
  | none =>
    rw [publishedRows_miss rows priv name i (indexed_nodup rows h) hp hf]
    exact h
  | some t =>
    rw [publishedRows_hit rows priv name i t h hp hf]
    exact indexed_append_at rows h t

theorem publishedRows_keyed (rows : List (Nat × Task))
    (priv : List (Nat × (String × Task))) (name : String) (i : Nat)
    (h : keyed rows) (hp : priv.Nodup) : keyed (publishedRows rows priv name i) := by
  cases hf : foundPrivate name i priv with
  | none =>
    rw [publishedRows_miss rows priv name i (keyed_nodup rows h) hp hf]
    exact h
  | some t =>
    rw [publishedRows_hit_keyed rows priv name i t h hp hf]
    exact keyed_append_fresh rows h t

/-- A missing private item publishes nothing. -/
theorem publishPrivate_miss (cat : Catalog) (name : String) (i : Nat)
    (hf : foundPrivate name i (readPrivate cat) = none) :
    publishPrivate cat name i = cat := by
  have hdrop := deletePrivate_miss cat name i hf
  have hempty := singular_private_empty cat name i hf
  have hstore : storeTodos cat (publishQuery todosRel privateRel name i) = cat := by
    unfold storeTodos
    apply Catalog.assign_same
    unfold publishQuery
    rw [pick_no _ _ _ hempty]
    unfold todosRel
    rw [relvar_rows]
  unfold publishPrivate
  rw [hstore]
  exact hdrop

theorem readTodos_dropStored (cat : Catalog) (rows : List (Nat × Task))
    (name : String) (i : Nat) (h : readTodos cat = some rows) :
    readTodos (storeTodos (storePrivate cat (concealQuery todosRel privateRel name i))
      (dropQuery todosRel i)) = some (deletedRows i rows) := by
  have hread : readTodos (storePrivate cat (concealQuery todosRel privateRel name i)) =
      some rows := by
    rw [readTodos_storePrivate, h]
  unfold readTodos storeTodos
  rw [Catalog.read_assign_of_some
      (storePrivate cat (concealQuery todosRel privateRel name i))
      rowCodec todosName (dropQuery todosRel i) (by simpa [readTodos] using hread),
    drop_eval (storePrivate cat (concealQuery todosRel privateRel name i)) rows i hread]
  unfold deletedRows
  rfl

theorem readTodos_concealPublic (cat : Catalog) (rows : List (Nat × Task))
    (name : String) (i : Nat) (h : readTodos cat = some rows) :
    readTodos (concealPublic cat name i) = some (deletedRows i rows) := by
  unfold concealPublic
  rw [readTodos_storeTagsFrom]
  exact readTodos_dropStored cat rows name i h

theorem readTags_concealPublic (cat : Catalog) (rows : List (Nat × Task))
    (name : String) (i : Nat) (h : readTodos cat = some rows) :
    readTags (concealPublic cat name i) =
      deletedTags i rows (readTags cat) := by
  unfold concealPublic readTags storeTagsFrom
  rw [Catalog.readList_assignFrom cat
    (storeTodos (storePrivate cat (concealQuery todosRel privateRel name i))
      (dropQuery todosRel i))
    tagCodec tagsName (dropTagsOf todosRel tagsRel i)]
  exact dropTagsOf_eval cat rows i h

theorem readSession_concealPublic (cat : Catalog) (name : String) (i : Nat) :
    readSession (concealPublic cat name i) = readSession cat := by
  unfold concealPublic
  rw [readSession_storeTagsFrom, readSession_storeTodos, readSession_storePrivate]

theorem readPrivate_concealStored (cat : Catalog) (name : String) (i : Nat) :
    readPrivate (concealPublic cat name i) =
      cat.eval (concealQuery todosRel privateRel name i) := by
  unfold concealPublic
  rw [readPrivate_storeTagsFrom, readPrivate_storeTodos]
  unfold readPrivate storePrivate
  exact Catalog.readList_assign cat privateCodec privateName
    (concealQuery todosRel privateRel name i)

theorem foundItem_ge (rows : List (Nat × Task)) (h : indexed rows) (i : Nat)
    (hf : foundItem i rows = none) : rows.length ≤ i := by
  by_cases hlt : i < rows.length
  · have hs := foundItem_some rows h i hlt
    rw [hf] at hs
    cases hs
  · exact Nat.le_of_not_lt hlt

/-- No row of `rows` has key `i`, so the id restriction is empty. -/
theorem one_absent (rows : List (Nat × Task)) (i : Nat) (hnd : rows.Nodup)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i) :
    Catalog.eval Catalog.empty (oneQuery (ofList rows) i) = [] :=
  Crud.read_key_miss rows hnd i hmiss

/-- A key that is not stored is the miss `foundItem` returns. -/
theorem foundItem_absent (rows : List (Nat × Task)) (h : keyed rows) (i : Nat)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i) : foundItem i rows = none := by
  unfold foundItem
  rw [one_absent rows i (keyed_nodup rows h) hmiss]
  rfl

theorem singular_of_absent (rows : List (Nat × Task)) (i : Nat) (hnd : rows.Nodup)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i) :
    Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) i)) = [] :=
  Crud.singular_key_miss rows hnd i hmiss

/-- Deleting an id that is not stored leaves the rows. -/
theorem deletedRows_absent (i : Nat) (rows : List (Nat × Task)) (hnd : rows.Nodup)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i) : deletedRows i rows = rows :=
  Crud.delete_key_miss rows hnd i hmiss

/-- Deleting an id removes every row with that key. -/
theorem deletedRows_key_absent (i : Nat) (rows : List (Nat × Task)) (hnd : rows.Nodup) :
    ∀ p ∈ deletedRows i rows, p.1 ≠ i :=
  fun _ hp => Crud.delete_fst_ne rows hnd i hp

/-- Tags stay when the public id is not one row. -/
theorem deletedTags_absent (i : Nat) (rows : List (Nat × Task)) (tags : List (Nat × String))
    (hnd : rows.Nodup) (htag : tags.Nodup) (hmiss : ∀ p ∈ rows, p.1 ≠ i) :
    deletedTags i rows tags = tags := by
  unfold deletedTags dropTagsOf
  have hflag :
      (Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) i))).isEmpty = true := by
    rw [singular_of_absent rows i hnd hmiss]
    rfl
  rw [pick_no _ _ _ hflag, ofList_rows tags htag]

/-- A public id that is not stored makes `concealQuery` the private relvar. -/
theorem concealQuery_absent (cat : Catalog) (rows : List (Nat × Task)) (name : String) (i : Nat)
    (h : readTodos cat = some rows) (hmiss : ∀ p ∈ rows, p.1 ≠ i) :
    cat.eval (concealQuery todosRel privateRel name i) = readPrivate cat := by
  have hflag : (cat.eval (singular (oneQuery todosRel i))).isEmpty = true := by
    have hsame : cat.eval (singular (oneQuery todosRel i)) =
        Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) i)) := by
      unfold singular oneQuery
      simp [restrict_rows, count_rows, eval_todos cat rows h,
        ofList_rows rows (read_nodup cat rows h)]
    rw [hsame, singular_of_absent rows i (read_nodup cat rows h) hmiss]
    rfl
  unfold concealQuery
  rw [pick_no _ _ _ hflag]
  exact eval_private cat

/-- Concealing an id that is not stored writes nothing. -/
theorem concealPublic_absent (cat : Catalog) (name : String) (i : Nat)
    (rows : List (Nat × Task)) (h : readTodos cat = some rows)
    (hmiss : ∀ p ∈ rows, p.1 ≠ i) : concealPublic cat name i = cat := by
  have hnd := read_nodup cat rows h
  have hpriv : storePrivate cat (concealQuery todosRel privateRel name i) = cat := by
    unfold storePrivate
    apply Catalog.assign_same
    rw [concealQuery_absent cat rows name i h hmiss]
    unfold readPrivate
    rfl
  have htodos : storeTodos (storePrivate cat (concealQuery todosRel privateRel name i))
      (dropQuery todosRel i) = cat := by
    rw [hpriv]
    unfold storeTodos
    apply Catalog.assign_same
    have heval : cat.eval (dropQuery todosRel i) = deletedRows i rows := by
      rw [deletedRows]
      exact drop_eval cat rows i h
    rw [heval, deletedRows_absent i rows hnd hmiss]
    exact (Catalog.readList_of_read cat rowCodec todosName
      (by simpa [readTodos] using h)).symm
  have htags : Catalog.assign cat tagCodec tagsName (dropTagsOf todosRel tagsRel i) = cat := by
    apply Catalog.assign_same
    rw [dropTagsOf_eval cat rows i h,
      deletedTags_absent i rows (readTags cat) hnd (readTags_nodup cat) hmiss]
    unfold readTags
    rfl
  unfold concealPublic
  rw [htodos]
  exact htags

/-- An unreadable public relvar conceals nothing. -/
theorem concealPublic_unreadable (cat : Catalog) (name : String) (i : Nat)
    (h : readTodos cat = none) : concealPublic cat name i = cat := by
  have hlist : Catalog.readList cat rowCodec todosName = [] :=
    Catalog.readList_of_none cat rowCodec todosName (readTodos_read_none cat h)
  have hempty : cat.eval (oneQuery todosRel i) = [] := by
    unfold oneQuery
    rw [restrict_rows]
    unfold todosRel
    rw [relvar_rows, hlist]
    simp
  have hflag : (cat.eval (singular (oneQuery todosRel i))).isEmpty = true := by
    rw [singular_ne_one (oneQuery todosRel i) (by rw [hempty]; simp)]
    rfl
  have hpriv : storePrivate cat (concealQuery todosRel privateRel name i) = cat := by
    unfold storePrivate
    apply Catalog.assign_same
    unfold concealQuery
    rw [pick_no _ _ _ hflag, eval_private]
    rfl
  have htodos : storeTodos (storePrivate cat (concealQuery todosRel privateRel name i))
      (dropQuery todosRel i) = cat := by
    rw [hpriv]
    unfold storeTodos
    apply Catalog.assign_same
    rw [dropQuery, delete_rows]
    unfold todosRel
    rw [relvar_rows, hlist]
    simp
  have htags : Catalog.assign cat tagCodec tagsName (dropTagsOf todosRel tagsRel i) = cat := by
    apply Catalog.assign_same
    unfold dropTagsOf
    rw [pick_no _ _ _ hflag]
    unfold tagsRel
    rw [relvar_rows]
  unfold concealPublic
  rw [htodos]
  exact htags

/-- A missing public item makes `concealQuery` the private relvar. -/
theorem concealQuery_id (cat : Catalog) (rows : List (Nat × Task)) (name : String) (i : Nat)
    (h : readTodos cat = some rows) (hi : indexed rows) (hle : rows.length ≤ i) :
    cat.eval (concealQuery todosRel privateRel name i) = readPrivate cat := by
  have hflag : (cat.eval (singular (oneQuery todosRel i))).isEmpty = true := by
    have hsame : cat.eval (singular (oneQuery todosRel i)) =
        Catalog.eval Catalog.empty (singular (oneQuery (ofList rows) i)) := by
      unfold singular oneQuery
      simp [restrict_rows, count_rows, eval_todos cat rows h,
        ofList_rows rows (read_nodup cat rows h)]
    rw [hsame, singular_miss rows hi i hle]
    rfl
  unfold concealQuery
  rw [pick_no _ _ _ hflag]
  exact eval_private cat

/-- A missing public item conceals nothing. -/
theorem concealPublic_miss (cat : Catalog) (name : String) (i : Nat)
    (rows : List (Nat × Task)) (h : readTodos cat = some rows) (hi : indexed rows)
    (hf : foundItem i rows = none) :
    concealPublic cat name i = cat := by
  have hle := foundItem_ge rows hi i hf
  have hpriv : storePrivate cat (concealQuery todosRel privateRel name i) = cat := by
    unfold storePrivate
    apply Catalog.assign_same
    rw [concealQuery_id cat rows name i h hi hle]
    unfold readPrivate
    rfl
  have htodos : storeTodos (storePrivate cat (concealQuery todosRel privateRel name i))
      (dropQuery todosRel i) = cat := by
    rw [hpriv]
    unfold storeTodos
    apply Catalog.assign_same
    have heval : cat.eval (dropQuery todosRel i) = deletedRows i rows := by
      rw [deletedRows]
      exact drop_eval cat rows i h
    rw [heval, deletedRows_miss i rows hi hle]
    exact (Catalog.readList_of_read cat rowCodec todosName
      (by simpa [readTodos] using h)).symm
  have htags : Catalog.assign cat tagCodec tagsName (dropTagsOf todosRel tagsRel i) = cat := by
    apply Catalog.assign_same
    rw [dropTagsOf_eval cat rows i h,
      deletedTags_miss i rows (readTags cat) hi hle (readTags_nodup cat)]
    unfold readTags
    rfl
  unfold concealPublic
  rw [htodos]
  exact htags

theorem dropPrivate_eval (cat : Catalog) (name : String) (i : Nat) :
    cat.eval (dropPrivateQuery privateRel name i) =
      Catalog.eval Catalog.empty
        (dropPrivateQuery (ofList (readPrivate cat)) name i) := by
  unfold dropPrivateQuery
  simp [pick_rows, singular_rows, restrict_rows, update_rows, delete_rows, eval_private,
    ofList_rows (readPrivate cat) (readPrivate_nodup cat)]

theorem readPrivate_publishPrivate (cat : Catalog) (name : String) (i : Nat) :
    readPrivate (publishPrivate cat name i) =
      Catalog.eval Catalog.empty
        (dropPrivateQuery (ofList (readPrivate cat)) name i) := by
  unfold publishPrivate
  rw [readPrivate_store]
  rw [dropPrivate_eval (storeTodos cat (publishQuery todosRel privateRel name i)) name i,
    readPrivate_storeTodos]

theorem foundPrivate_one (name : String) (i : Nat) (t : Task) :
    foundPrivate name i [(i, (name, t))] = some t := by
  unfold foundPrivate
  rw [restrict_rows,
    ofList_rows ([(i, (name, t))] : List (Nat × (String × Task))) (by simp)]
  have hfilter : ([(i, (name, t))] : List (Nat × (String × Task))).filter (owned name i) =
      [(i, (name, t))] := by
    unfold owned
    simp
  rw [hfilter]

/-- Deleting the only private row of `name` leaves none. -/
theorem dropPrivate_one (name : String) (t : Task) :
    Catalog.eval Catalog.empty
      (dropPrivateQuery (ofList [(0, (name, t))]) name 0) = [] := by
  unfold dropPrivateQuery
  have hflag : ¬ ((Catalog.eval Catalog.empty
      (singular (restrict (ofList [(0, (name, t))]) (owned name 0)))).isEmpty = true) := by
    unfold singular
    rw [restrict_rows, count_rows, restrict_rows,
      ofList_rows ([(0, (name, t))] : List (Nat × (String × Task))) (by simp)]
    unfold owned
    simp
  rw [pick_yes _ _ _ hflag, update_rows, delete_rows,
    ofList_rows ([(0, (name, t))] : List (Nat × (String × Task))) (by simp)]
  unfold owned shiftPrivate
  simp

theorem conceal_eval (cat : Catalog) (rows : List (Nat × Task)) (name : String) (i : Nat)
    (h : readTodos cat = some rows) :
    cat.eval (concealQuery todosRel privateRel name i) =
      Catalog.eval Catalog.empty
        (concealQuery (ofList rows) (ofList (readPrivate cat)) name i) := by
  unfold concealQuery concealRow ownerTask
  simp [pick_rows, singular_rows, oneQuery, join_rows, count_rows, project_rows,
    restrict_rows, union_rows, eval_todos cat rows h, eval_private,
    ofList_rows rows (read_nodup cat rows h),
    ofList_rows (readPrivate cat) (readPrivate_nodup cat)]

/-- Concealing the only public item into an empty private list stores it at index 0. -/
theorem conceal_one (name : String) (t : Task) :
    Catalog.eval Catalog.empty
      (concealQuery (ofList [(0, t)])
        (ofList ([] : List (Nat × (String × Task)))) name 0) =
      [(0, (name, t))] := by
  have hi : indexed [(0, t)] := by
    rw [indexed_iff]
    simp
  have hone : Catalog.eval Catalog.empty (oneQuery (ofList [(0, t)]) 0) = [(0, t)] := by
    rw [one_rows [(0, t)] hi 0]
    simp
  have howner : Catalog.eval Catalog.empty (ownerTask (ofList [(0, t)]) name 0) =
      [(name, t)] := by
    unfold ownerTask
    exact project_singleton (oneQuery (ofList [(0, t)]) 0) (fun p => (name, p.2)) (0, t) hone
  have hjoin : Catalog.eval Catalog.empty
      (concealRow (ofList [(0, t)])
        (ofList ([] : List (Nat × (String × Task)))) name 0) =
      [(0, (name, t))] := by
    unfold concealRow
    have hj := join_count_singleton
      (restrict (ofList ([] : List (Nat × (String × Task)))) (ownerIs name))
      (ownerTask (ofList [(0, t)]) name 0)
      (name, t) (fun _ _ => true) howner (by simp)
    have hlen : (Catalog.eval Catalog.empty
        (restrict (ofList ([] : List (Nat × (String × Task)))) (ownerIs name))).length = 0 := by
      rw [restrict_rows, ofList_rows ([] : List (Nat × (String × Task))) (by simp)]
      simp
    rw [hlen] at hj
    exact hj
  unfold concealQuery
  rw [pick_index_hit [(0, t)] hi 0 (by simp)
    (union (ofList ([] : List (Nat × (String × Task))))
      (concealRow (ofList [(0, t)])
        (ofList ([] : List (Nat × (String × Task)))) name 0))
    (ofList ([] : List (Nat × (String × Task))))]
  rw [union_indexed_row ([] : List (Nat × (String × Task))) indexed_nil
    (concealRow (ofList [(0, t)])
      (ofList ([] : List (Nat × (String × Task)))) name 0)
    (name, t) hjoin]
  simp

theorem publish_public_one (cat : Catalog) (name : String) (t : Task)
    (h : readTodos cat = some []) (hp : readPrivate cat = [(0, (name, t))]) :
    readTodos (publishPrivate cat name 0) = some [(0, t)] := by
  have hi : indexed ([] : List (Nat × Task)) := by
    rw [indexed_iff]
    simp
  rw [readTodos_publishPrivate cat [] name 0 h, hp,
    publishedRows_hit [] [(0, (name, t))] name 0 t hi (by simp) (foundPrivate_one name 0 t)]
  simp

theorem publish_private_clears (cat : Catalog) (name : String) (t : Task)
    (hp : readPrivate cat = [(0, (name, t))]) :
    readPrivate (publishPrivate cat name 0) = [] := by
  rw [readPrivate_publishPrivate cat name 0, hp, dropPrivate_one]

theorem conceal_public_one (cat : Catalog) (name : String) (t : Task)
    (h : readTodos cat = some [(0, t)]) :
    readTodos (concealPublic cat name 0) = some [] := by
  have hi : indexed [(0, t)] := by
    rw [indexed_iff]
    simp
  have hlt : 0 < [(0, t)].length := by simp
  rw [readTodos_concealPublic cat [(0, t)] name 0 h,
    deletedRows_hit 0 [(0, t)] hi hlt, drop_rows [(0, t)] hi 0 hlt]
  simp

theorem conceal_private_one (cat : Catalog) (name : String) (t : Task)
    (h : readTodos cat = some [(0, t)]) (hp : readPrivate cat = []) :
    readPrivate (concealPublic cat name 0) = [(0, (name, t))] := by
  rw [readPrivate_concealStored, conceal_eval cat [(0, t)] name 0 h, hp, conceal_one]

theorem deletedTags_nil (i : Nat) (rows : List (Nat × Task)) (h : indexed rows)
    (hlt : i < rows.length) : deletedTags i rows [] = [] := by
  rw [deletedTags_hit i rows [] h hlt]
  unfold dropTags
  rw [delete_rows, ofList_rows ([] : List (Nat × String)) (by simp)]
  simp

theorem mine_one (name : String) (t : Task) :
    mine name [(0, (name, t))] = [(0, t)] := by
  unfold mine ownerIs
  simp

end Todo
