/-
An append-only edit log of a `Seq`. `Record` stores the bytes of each edit,
newest first, and `recover` rebuilds the sequence. `Trace` stores one
checkpoint and the requests since.
-/

import Web.Persist.Codec
import Web.App
import Web.Seq

namespace Web

open Http

/-- An application together with a codec for its state. -/
structure Durable (S : Type) where
  app : App S
  codec : Codec S

/-- The bytes that store `s`. -/
def snapshot {S : Type} (d : Durable S) (s : S) : ByteArray :=
  (d.codec.save s).toByteArray

/-- The state stored in `saved`, when the bytes are a snapshot. -/
def restore {S : Type} (d : Durable S) (saved : ByteArray) : Option S :=
  loadExact d.codec saved.data.toList

theorem restore_snapshot {S : Type} (d : Durable S) (s : S) :
    restore d (snapshot d s) = some s := by
  unfold restore snapshot
  rw [List.toList_data_toByteArray]
  exact loadExact_save d.codec s

/-- The next step from a restored snapshot is the step from `s`. -/
theorem resume_step {S : Type} (d : Durable S) (req : Request) (s s' : S)
    (h : restore d (snapshot d s) = some s') :
    d.app.step req s' = d.app.step req s := by
  rw [restore_snapshot] at h
  cases h
  rfl

/-- One change to a sequence. `push` adds at the end, `set` replaces one index,
and `erase` drops one index. -/
inductive Edit (α : Type) where
  | push (a : α)
  | set (i : Nat) (a : α)
  | erase (i : Nat)

namespace Edit

def apply {α : Type} (e : Edit α) (s : Seq α) : Seq α :=
  match e with
  | .push a => s.push a
  | .set i a => s.set i a
  | .erase i => s.erase i

end Edit

private def editSave {α : Type} (c : Codec α) : Edit α → List UInt8
  | .push a => 0 :: c.save a
  | .set i a => 1 :: natCodec.save i ++ c.save a
  | .erase i => 2 :: natCodec.save i

private def editLoad {α : Type} (c : Codec α) : List UInt8 → Option (Edit α × List UInt8)
  | 0 :: bs =>
    match c.load bs with
    | some (a, rest) => some (.push a, rest)
    | none => none
  | 1 :: bs =>
    match natCodec.load bs with
    | some (i, rest) =>
      match c.load rest with
      | some (a, rest') => some (.set i a, rest')
      | none => none
    | none => none
  | 2 :: bs =>
    match natCodec.load bs with
    | some (i, rest) => some (.erase i, rest)
    | none => none
  | _ => none

private theorem edit_round {α : Type} (c : Codec α) (e : Edit α) (rest : List UInt8) :
    editLoad c (editSave c e ++ rest) = some (e, rest) := by
  cases e with
  | push a => simp [editSave, editLoad, c.round]
  | erase i => simp [editSave, editLoad, natCodec.round]
  | set i a =>
    simp [editSave, editLoad, natCodec.round, c.round]

/-- Bytes for one `Edit`. The tag is `0` for push, `1` for set, and `2` for erase. -/
def editCodec {α : Type} (c : Codec α) : Codec (Edit α) where
  save := editSave c
  load := editLoad c
  round := edit_round c

/-- The bytes of each edit, newest first. The sequence is rebuilt by `recover`. -/
structure Record (α : Type) where
  chunks : List (List UInt8)

namespace Record

def empty {α : Type} : Record α where
  chunks := []

/-- Cons the bytes of `e`. The previous chunks stay shared. -/
def write {α : Type} (c : Codec α) (e : Edit α) (r : Record α) : Record α where
  chunks := (editCodec c).save e :: r.chunks

theorem write_chunks_tail {α : Type} (c : Codec α) (e : Edit α) (r : Record α) :
    (write c e r).chunks.tail = r.chunks := rfl

/-- Rebuild the sequence by applying the oldest edit first. -/
def recover {α : Type} (c : Codec α) : List (List UInt8) → Option (Seq α)
  | [] => some Seq.empty
  | chunk :: older =>
    match recover c older with
    | none => none
    | some s =>
      match loadExact (editCodec c) chunk with
      | none => none
      | some e => some (e.apply s)

theorem recover_write {α : Type} (c : Codec α) (e : Edit α) (r : Record α) (s : Seq α)
    (h : recover c r.chunks = some s) :
    recover c (write c e r).chunks = some (e.apply s) := by
  have he : loadExact (editCodec c) ((editCodec c).save e) = some e :=
    loadExact_save (editCodec c) e
  simp [write, recover, h, he]

/-- A sequence rebuilt from edit bytes satisfies `Inv`. -/
theorem recover_inv {α : Type} (c : Codec α) (chunks : List (List UInt8)) (s : Seq α)
    (h : recover c chunks = some s) : s.Inv := by
  induction chunks generalizing s with
  | nil =>
    simp [recover] at h
    subst h
    exact Seq.empty_inv
  | cons chunk older ih =>
    unfold recover at h
    cases hrec : recover c older with
    | none => simp [hrec] at h
    | some t =>
      cases he : loadExact (editCodec c) chunk with
      | none => simp [hrec, he] at h
      | some e =>
        simp [hrec, he] at h
        subst h
        have ht : t.Inv := ih t hrec
        cases e with
        | push a => exact Seq.inv_push t a ht
        | set i a => exact Seq.inv_set t i a ht
        | erase i => exact Seq.inv_erase t i ht

end Record

/-- The checkpoint the run started from, and the requests since, newest first. -/
structure Trace (S : Type) where
  origin : ByteArray
  reqs : List Request

namespace Trace

def start {S : Type} (d : Durable S) (s : S) : Trace S where
  origin := snapshot d s
  reqs := []

/-- Record one more request. The origin checkpoint stays as it is. -/
def note {S : Type} (t : Trace S) (req : Request) : Trace S where
  origin := t.origin
  reqs := req :: t.reqs

end Trace

/-- Restore the origin, then run the requests from oldest to newest. -/
def replay {S : Type} (d : Durable S) (t : Trace S) : Option (S × List Response) :=
  match restore d t.origin with
  | none => none
  | some s => some (run d.app s t.reqs.reverse)

theorem replay_start {S : Type} (d : Durable S) (s : S) :
    replay d (Trace.start d s) = some (s, []) := by
  simp [replay, Trace.start, restore_snapshot, run]

theorem replay_note {S : Type} (d : Durable S) (t : Trace S) (req : Request)
    (s : S) (resps : List Response) (h : replay d t = some (s, resps)) :
    replay d (t.note req) =
      some (let (s2, resp) := d.app.step req s; (s2, resps ++ [resp])) := by
  unfold replay at h ⊢
  unfold Trace.note
  cases ho : restore d t.origin with
  | none => simp [ho] at h
  | some s0 =>
    rw [ho] at h
    injection h with hrun
    simp [List.reverse_cons, hrun, run_append, run]

private def counterApp : App Nat where
  init := 0
  step := fun _ n => (n + 1, Response.ok ByteArray.empty)

private def counterDurable : Durable Nat where
  app := counterApp
  codec := natCodec

#guard loadExact natCodec (natCodec.save 0) == some 0
#guard loadExact natCodec (natCodec.save 42) == some 42
#guard loadExact boolCodec (boolCodec.save false) == some false
#guard loadExact boolCodec (boolCodec.save true) == some true
#guard loadExact stringCodec (stringCodec.save "") == some ""
#guard loadExact stringCodec (stringCodec.save "a<b") == some "a<b"
#guard loadExact stringCodec (stringCodec.save "é") == some "é"
#guard loadExact (listCodec natCodec) ((listCodec natCodec).save [1, 2]) == some [1, 2]
#guard loadExact (pairCodec stringCodec boolCodec)
    ((pairCodec stringCodec boolCodec).save ("x", true)) == some ("x", true)
#guard restore counterDurable (snapshot counterDurable 7) == some 7
#guard
  match replay counterDurable ((Trace.start counterDurable 0).note (Request.get Target.root)) with
  | some (n, _) => n == 1
  | none => false
#guard
  let r := Record.write natCodec (.push 1) .empty
  let r' := Record.write natCodec (.push 2) r
  r'.chunks.tail == r.chunks &&
    match Record.recover natCodec r'.chunks with
    | some s => s.toList == [1, 2]
    | none => false


end Web
