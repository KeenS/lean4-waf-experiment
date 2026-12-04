/-
An application is a pure transition system on `Request` and `Response`.
`init` is the starting state. `step` consumes one request and returns the
next state together with the response. `run` applies `step` to a list of
requests, in order, and keeps each response. `run_append` splits that run
across a concatenated list. `run_ind` lifts a predicate preserved by one step
to the state after a whole run. `run_ind_side` is that induction when the step
also needs a side condition on the state it produces. `Idempotent`
says two identical requests of one method leave the same state as one.
`ReadsPosted` says the body of `get` after `post data` is `data`.
`store` is an example: its `PUT` is idempotent, and a `GET` reads the body just posted.
`serve` runs only buffers `parseRequest` accepts. `served_trace` says that run is
what the socket saw: each request is a `done` parse, and each response's bytes are
`serializeResponse` of the response in the trace.
-/

import Web.Http.Message
import Web.Http.Parse
import Web.Http.Roundtrip
import Web.Http.Serialize

namespace Web

open Http

/-- One step reads a request and the current state and returns the next state and the response. -/
structure App (S : Type) where
  init : S
  step : Request → S → S × Response

/-- Apply `step` to each request. The result is the final state and the responses, in request order. -/
def run {S : Type} (app : App S) (s : S) : List Request → S × List Response
  | [] => (s, [])
  | req :: reqs =>
    let (s1, resp) := app.step req s
    let (s2, resps) := run app s1 reqs
    (s2, resp :: resps)

/-- Split a run across a concatenated request list. -/
theorem run_append {S : Type} (app : App S) (s : S) (xs ys : List Request) :
    run app s (xs ++ ys) =
      (let (s1, r1) := run app s xs
       let (s2, r2) := run app s1 ys
       (s2, r1 ++ r2)) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons req xs ih => simp [run, ih]

/-- A predicate preserved by one `step` holds of the state after `run`. -/
theorem run_ind {S : Type} (app : App S) (P : S → Prop)
    (hstep : ∀ req s, P s → P (app.step req s).1)
    (s : S) (hs : P s) (reqs : List Request) :
    P (run app s reqs).1 := by
  induction reqs generalizing s with
  | nil =>
    simpa [run] using hs
  | cons req reqs ih =>
    have hs1 : P (app.step req s).1 := hstep req s hs
    have htail : P (run app (app.step req s).1 reqs).1 := ih _ hs1
    simpa [run] using htail

/-- A predicate whose step needs a side condition on the state that step produces.
`Q` holds of every prefix of `reqs`, including the empty prefix. The step uses
`Q` of the state after that request. -/
theorem run_ind_side {S : Type} (app : App S) (P : S → Prop) (Q : S → Prop)
    (h0 : P app.init)
    (hstep : ∀ req s, P s → Q (app.step req s).1 → P (app.step req s).1)
    (reqs : List Request)
    (hok : ∀ done rest, reqs = done ++ rest → Q (run app app.init done).1) :
    P (run app app.init reqs).1 := by
  have hbase : P (run app app.init []).1 := by
    simp [run]
    exact h0
  suffices acc : ∀ done rest, reqs = done ++ rest →
      P (run app app.init done).1 → P (run app app.init reqs).1 from
    acc [] reqs rfl hbase
  intro done rest hsplit hdone
  induction rest generalizing done with
  | nil =>
    rw [List.append_nil] at hsplit
    rw [hsplit]
    exact hdone
  | cons req rest ih =>
    have hre : reqs = (done ++ [req]) ++ rest := by
      rw [hsplit, List.append_assoc, List.singleton_append]
    have hsnoc :
        (run app app.init (done ++ [req])).1 =
          (app.step req (run app app.init done).1).1 := by
      rw [run_append]
      simp [run]
    have hmid : P (run app app.init (done ++ [req])).1 := by
      rw [hsnoc]
      exact hstep req (run app app.init done).1 hdone (by
        rw [← hsnoc]
        exact hok (done ++ [req]) rest hre)
    exact ih (done ++ [req]) hre hmid

/-- The state after two identical requests of method `m` equals the state after one. -/
def Idempotent {S : Type} (app : App S) (m : Method) : Prop :=
  ∀ s req, req.method = m →
    (app.step req (app.step req s).1).1 = (app.step req s).1

private def counter : App Nat where
  init := 0
  step := fun _ s => (s + 1, Response.ok ByteArray.empty)

private def oneGet : Request :=
  Request.get Target.root

#guard counter.init = 0
#guard (counter.step oneGet counter.init).1 = 1
#guard (counter.step oneGet counter.init).2.status == Status.ok
#guard (counter.step oneGet counter.init).2.body == ByteArray.empty
#guard (run counter 0 []).1 = 0
#guard (run counter 0 []).2 == []
#guard (run counter 0 [oneGet, oneGet]).1 = 2
#guard (run counter 0 [oneGet, oneGet]).2.map (·.body) == [ByteArray.empty, ByteArray.empty]

private theorem counter_mono (s : Nat) (reqs : List Request) :
    s ≤ (run counter s reqs).1 :=
  run_ind counter (fun n => s ≤ n)
    (fun _ n hn => by simpa [counter] using Nat.le_trans hn (Nat.le_succ n))
    s (Nat.le_refl s) reqs

private def keep : App Unit where
  init := ()
  step := fun _ s => (s, Response.ok ByteArray.empty)

private theorem keep_idempotent (m : Method) : Idempotent keep m := by
  intro s req _hm
  cases s
  rfl

/-- The body of `get` after `post data` is `data`. -/
def ReadsPosted {S : Type} (app : App S) (post : ByteArray → Request) (get : Request) : Prop :=
  ∀ s data,
    let (s1, _) := app.step (post data) s
    (app.step get s1).2.body = data

/-- Remembers the body of a `POST` and returns that body on any other method. -/
private def box : App ByteArray where
  init := ByteArray.empty
  step := fun req s =>
    match req.method with
    | .post => (req.body, Response.ok ByteArray.empty)
    | .get | .head | .put | .delete => (s, Response.ok s)

private theorem box_readsPosted :
    ReadsPosted box (fun data => Request.post Target.root data) (Request.get Target.root) := by
  intro s data
  simp [box, Request.post, Request.get, Response.ok]

/-- One document. `POST` and `PUT` store the request body. `GET`, `HEAD`, and `DELETE` return those bytes. -/
def store : App ByteArray where
  init := ByteArray.empty
  step := fun req s =>
    match req.method with
    | .post | .put => (req.body, Response.ok ByteArray.empty)
    | .get | .head | .delete => (s, Response.ok s)

/-- A second identical `PUT` leaves the same document as the first. -/
theorem store_put_idempotent : Idempotent store .put := by
  intro s req hm
  cases req
  subst hm
  rfl

/-- The body of `GET` after `POST data` is `data`. -/
theorem store_readsPosted (target : Target) :
    ReadsPosted store (fun data => Request.post target data) (Request.get target) := by
  intro s data
  simp [store, Request.post, Request.get, Response.ok]

#guard (store.step (Request.get Target.root)
    (store.step (Request.post Target.root ⟨#[9, 9]⟩) store.init).1).2.body == ⟨#[9, 9]⟩

/-- Each buffer is a `done` parse of the request beside it. -/
def RequestsDone : List ByteArray → List Request → Prop
  | [], [] => True
  | buf :: bufs, req :: reqs => (∃ n, parseRequest buf = .done req n) ∧ RequestsDone bufs reqs
  | _, _ => False

/-- Each buffer's `done` parse is the RFC 9112 message that denotes that request. -/
def RequestsSound : List ByteArray → List Request → Prop
  | [], [] => True
  | buf :: bufs, req :: reqs =>
      (∃ wire rest, buf.toList = wire ++ rest ∧ requestGrammar wire req) ∧ RequestsSound bufs reqs
  | _, _ => False

private def readDone (buf : ByteArray) : Option Request :=
  match parseRequest buf with
  | .done req _ => some req
  | .needMore => none
  | .error _ => none

private theorem readDone_done (buf : ByteArray) (req : Request) (h : readDone buf = some req) :
    ∃ n, parseRequest buf = .done req n := by
  cases hp : parseRequest buf with
  | done r n =>
    have h' : readDone buf = some r := by simp [readDone, hp]
    rw [h'] at h
    cases h
    exact ⟨n, rfl⟩
  | needMore => simp [readDone, hp] at h
  | error _ => simp [readDone, hp] at h

private def readAll : List ByteArray → Option (List Request)
  | [] => some []
  | buf :: bufs =>
    match readDone buf with
    | none => none
    | some req =>
      match readAll bufs with
      | none => none
      | some reqs => some (req :: reqs)

private theorem readAll_done : (bufs : List ByteArray) → (reqs : List Request) →
    readAll bufs = some reqs → RequestsDone bufs reqs
  | [], _, h => by
    simp [readAll] at h
    subst h
    simp [RequestsDone]
  | buf :: bufs, _, h => by
    cases hdone : readDone buf with
    | none => simp [readAll, hdone] at h
    | some req =>
      cases hrest : readAll bufs with
      | none => simp [readAll, hdone, hrest] at h
      | some rest =>
        simp [readAll, hdone, hrest] at h
        subst h
        exact ⟨readDone_done buf req hdone, readAll_done bufs rest hrest⟩

private theorem RequestsDone.sound {bufs : List ByteArray} {reqs : List Request} :
    RequestsDone bufs reqs → RequestsSound bufs reqs := by
  induction bufs generalizing reqs with
  | nil =>
    cases reqs with
    | nil =>
      intro _
      simp [RequestsSound]
    | cons _ _ =>
      intro h
      cases h
  | cons buf bufs ih =>
    cases reqs with
    | nil =>
      intro h
      cases h
    | cons req reqs =>
      intro h
      rcases h with ⟨⟨n, hn⟩, hrest⟩
      exact ⟨parseRequest_sound buf req n hn, ih hrest⟩

/-- Parse every buffer as one `done` request, run `app`, and serialize each response.
A buffer that is not `done` rejects the whole run. -/
def serve {S : Type} (app : App S) (s : S) (bufs : List ByteArray) :
    Option (S × List Request × List Response × List ByteArray) :=
  match readAll bufs with
  | none => none
  | some reqs =>
    some ((run app s reqs).1, reqs, (run app s reqs).2,
      ((run app s reqs).2).map serializeResponse)

/-- The run `serve` returns is the socket trace.
Each request is a `done` parse of its buffer, that parse is the request grammar,
and each response's bytes are `serializeResponse` of the response in the trace.
Those bytes parse back to that response. -/
theorem served_trace {S : Type} (app : App S) (s : S) (bufs : List ByteArray)
    (s' : S) (reqs : List Request) (resps : List Response) (wires : List ByteArray)
    (h : serve app s bufs = some (s', reqs, resps, wires)) :
    run app s reqs = (s', resps) ∧
      wires = resps.map serializeResponse ∧
        RequestsDone bufs reqs ∧
          RequestsSound bufs reqs ∧
            ∀ resp ∈ resps, parseResponse (serializeResponse resp) = .done resp := by
  cases hread : readAll bufs with
  | none => simp [serve, hread] at h
  | some got =>
    simp [serve, hread] at h
    rcases h with ⟨hs, hreqs, hresps, hwires⟩
    subst hreqs
    subst hs
    subst hresps
    refine ⟨rfl, hwires.symm, readAll_done bufs got hread, ?_, ?_⟩
    · exact RequestsDone.sound (readAll_done bufs got hread)
    · intro resp _
      exact parse_serialize resp

private def getRoot : ByteArray := "GET / HTTP/1.1\r\n\r\n".toByteArray

#guard serve store ByteArray.empty [getRoot] ==
  some (ByteArray.empty, [Request.get Target.root], [Response.ok ByteArray.empty],
    [serializeResponse (Response.ok ByteArray.empty)])
#guard serve store ByteArray.empty ["GET".toByteArray] == none

end Web
