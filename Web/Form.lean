/-
A form and its POST handler share one schema. The schema fixes the field names
and the value type. The page's inputs are those fields, the body is those
values in order, and the handler is `Values → Html` for that same schema.
The page emits the anti-forgery field exactly when `Form.forgery` is true,
which is also when `Form.run` requires the matching token.
-/

import Std.Data.String.ToNat
import Web.Html
import Web.Render
import Web.Http.Target

namespace Web

open Http

/-- A text field value: unreserved characters only, so it needs no escaping in the body. -/
def formTextOk (s : String) : Bool :=
  s.toList.all isUnreserved

structure FormText where
  value : String
  ok : formTextOk value = true

/-- A field name that `render` keeps, so the input is not dropped. -/
structure FieldName where
  value : String
  ok : nameOk value.toList = true

/-- Fields in order. `Values` is the product of the field types, ending in `Unit`. -/
inductive Schema : Type → Type 1 where
  | nil : Schema Unit
  | text : FieldName → Schema ρ → Schema (FormText × ρ)
  | nat : FieldName → Schema ρ → Schema (Nat × ρ)

/-- `type` and `name` of each input, in schema order. -/
def schemaFields {ρ : Type} : Schema ρ → List (String × String)
  | .nil => []
  | .text name rest => ("text", name.value) :: schemaFields rest
  | .nat name rest => ("number", name.value) :: schemaFields rest

def lookupAttr (name : String) : List Attr → Option String
  | [] => none
  | a :: as => if a.name == name then some a.value else lookupAttr name as

/-- Inputs of a form, in order. Each is `(type, name)`. -/
def readInputs : List Html → List (String × String)
  | [] => []
  | .el .input attrs _ :: hs =>
    match lookupAttr "type" attrs, lookupAttr "name" attrs with
    | some t, some n => (t, n) :: readInputs hs
    | _, _ => readInputs hs
  | _ :: hs => readInputs hs

def inputs {ρ : Type} : Schema ρ → List Html
  | .nil => []
  | .text name rest =>
    .el .input [⟨"type", "text"⟩, ⟨"name", name.value⟩] [] :: inputs rest
  | .nat name rest =>
    .el .input [⟨"type", "number"⟩, ⟨"name", name.value⟩] [] :: inputs rest

private theorem type_ne_name : ("type" == "name") = false := by
  native_decide

theorem read_inputs {ρ : Type} (s : Schema ρ) : readInputs (inputs s) = schemaFields s := by
  induction s with
  | nil => simp [inputs, readInputs, schemaFields]
  | text name rest ih =>
    simp [inputs, readInputs, lookupAttr, schemaFields, type_ne_name, ih]
  | nat name rest ih =>
    simp [inputs, readInputs, lookupAttr, schemaFields, type_ne_name, ih]

/-- The form element for `s`. `method` is `post`. The inputs are `s`'s fields. -/
def formHtml (action : String) {ρ : Type} (s : Schema ρ) : Html :=
  .el .form [⟨"method", "post"⟩, ⟨"action", action⟩] (inputs s)

/-- Name of the hidden anti-forgery input. -/
def forgeryName : String := "csrf"

private theorem text_ne_hidden : ("text" == "hidden") = false := by
  native_decide

private theorem number_ne_hidden : ("number" == "hidden") = false := by
  native_decide

private theorem type_ne_value : ("type" == "value") = false := by
  native_decide

private theorem name_ne_value : ("name" == "value") = false := by
  native_decide

private theorem forgeryName_ok : nameOk forgeryName.toList = true := by
  native_decide

/-- The hidden input, or nothing when the handler does not require a token. -/
def forgeryInput : Option FormText → List Html
  | none => []
  | some t =>
    [.el .input [⟨"type", "hidden"⟩, ⟨"name", forgeryName⟩, ⟨"value", t.value⟩] []]

/-- Value of the anti-forgery input, if the page emitted one. -/
def forgeryValue : List Html → Option String
  | [] => none
  | .el .input attrs _ :: hs =>
    if lookupAttr "type" attrs == some "hidden" && lookupAttr "name" attrs == some forgeryName then
      lookupAttr "value" attrs
    else
      forgeryValue hs
  | _ :: hs => forgeryValue hs

private theorem forgeryValue_inputs {ρ : Type} (s : Schema ρ) (hs : List Html) :
    forgeryValue (inputs s ++ hs) = forgeryValue hs := by
  induction s with
  | nil => simp [inputs]
  | text _ rest ih =>
    simp [inputs, forgeryValue, lookupAttr, type_ne_name, text_ne_hidden, ih]
  | nat _ rest ih =>
    simp [inputs, forgeryValue, lookupAttr, type_ne_name, number_ne_hidden, ih]

private theorem forgeryValue_token (t : FormText) :
    forgeryValue (forgeryInput (some t)) = some t.value := by
  simp [forgeryInput, forgeryValue, lookupAttr, type_ne_name, type_ne_value, name_ne_value]

/-- Pairs the schema would submit, in order. -/
def pairs {ρ : Type} : Schema ρ → ρ → List (String × String)
  | .nil, () => []
  | .text name rest, (t, tail) => (name.value, t.value) :: pairs rest tail
  | .nat name rest, (n, tail) => (name.value, Nat.repr n) :: pairs rest tail

private def encodeTail : List (String × String) → String
  | [] => ""
  | (n, v) :: ps => "&" ++ n ++ "=" ++ v ++ encodeTail ps

def encodePairs : List (String × String) → String
  | [] => ""
  | (n, v) :: ps => n ++ "=" ++ v ++ encodeTail ps

/-- `application/x-www-form-urlencoded` body for these values. No extra fields. -/
def encode {ρ : Type} (s : Schema ρ) (v : ρ) : String :=
  encodePairs (pairs s v)

private def charsTail : List (String × String) → List Char
  | [] => []
  | (n, v) :: ps => '&' :: n.toList ++ '=' :: v.toList ++ charsTail ps

private def charsPairs : List (String × String) → List Char
  | [] => []
  | (n, v) :: ps => n.toList ++ '=' :: v.toList ++ charsTail ps

private theorem eqChars : ("=").toList = ['='] := by
  rfl

private theorem ampChars : ("&").toList = ['&'] := by
  rfl

private theorem encodeTail_toList : ∀ ps, (encodeTail ps).toList = charsTail ps
  | [] => by simp [encodeTail, charsTail]
  | (n, v) :: ps => by
    simp [encodeTail, charsTail, String.toList_append, encodeTail_toList ps, ampChars, eqChars]

private theorem encodePairs_toList : ∀ ps, (encodePairs ps).toList = charsPairs ps
  | [] => by simp [encodePairs, charsPairs]
  | (n, v) :: ps => by
    simp [encodePairs, charsPairs, String.toList_append, encodeTail_toList, eqChars]

/-- Parser phase. `start` is before a pair, `name` is inside a name, `value` is inside a value. -/
inductive ParsePhase where
  | start
  | name (rev : List Char)
  | value (nameRev valRev : List Char)

def parsePhase : ParsePhase → List Char → Option (List (String × String))
  | .start, [] => some []
  | .name _, [] => none
  | .value nameRev valRev, [] =>
    some [(String.ofList nameRev.reverse, String.ofList valRev.reverse)]
  | .start, c :: cs =>
    if c == '&' || c == '=' then none
    else parsePhase (.name [c]) cs
  | .name rev, c :: cs =>
    if c == '=' then parsePhase (.value rev []) cs
    else if c == '&' then none
    else parsePhase (.name (c :: rev)) cs
  | .value nameRev valRev, c :: cs =>
    if c == '&' then
      (parsePhase .start cs).map fun rest =>
        (String.ofList nameRev.reverse, String.ofList valRev.reverse) :: rest
    else if c == '=' then none
    else parsePhase (.value nameRev (c :: valRev)) cs

def parsePairs (cs : List Char) : Option (List (String × String)) :=
  parsePhase .start cs

private def neSep (c : Char) : Prop :=
  (c == '&') = false ∧ (c == '=') = false

private theorem name_amp : isNameChar '&' = false := by
  native_decide

private theorem name_eq : isNameChar '=' = false := by
  native_decide

private theorem unreserved_amp : isUnreserved '&' = false := by
  native_decide

private theorem unreserved_eq : isUnreserved '=' = false := by
  native_decide

private theorem nameChar_neSep {c : Char} (h : isNameChar c = true) : neSep c := by
  constructor
  · cases hb : c == '&' with
    | false => rfl
    | true =>
      rw [beq_iff_eq.mp hb] at h
      simp [name_amp] at h
  · cases hb : c == '=' with
    | false => rfl
    | true =>
      rw [beq_iff_eq.mp hb] at h
      simp [name_eq] at h

private theorem unreserved_neSep {c : Char} (h : isUnreserved c = true) : neSep c := by
  constructor
  · cases hb : c == '&' with
    | false => rfl
    | true =>
      rw [beq_iff_eq.mp hb] at h
      simp [unreserved_amp] at h
  · cases hb : c == '=' with
    | false => rfl
    | true =>
      rw [beq_iff_eq.mp hb] at h
      simp [unreserved_eq] at h

private theorem nameOkTail_mem : ∀ cs, nameOkTail cs = true → ∀ c ∈ cs, isNameChar c = true
  | [], _, _, hc => by simp at hc
  | _ :: cs, h, _, hc => by
    simp [nameOkTail] at h
    simp [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h.1
    · exact nameOkTail_mem cs h.2 _ hc

private theorem nameOk_mem {cs : List Char} (h : nameOk cs = true) : ∀ c ∈ cs, isNameChar c = true := by
  cases cs with
  | nil => simp [nameOk] at h
  | cons c cs =>
    simp [nameOk] at h
    intro d hd
    simp [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact h.1
    · exact nameOkTail_mem cs h.2 d hd

private theorem nameOk_neSep {s : String} (h : nameOk s.toList = true) : ∀ c ∈ s.toList, neSep c :=
  fun c hc => nameChar_neSep (nameOk_mem h c hc)

private theorem nameOk_nonempty {s : String} (h : nameOk s.toList = true) : s.toList ≠ [] := by
  intro hempty
  simp [nameOk, hempty] at h

private theorem formText_neSep {s : String} (h : formTextOk s = true) : ∀ c ∈ s.toList, neSep c := by
  rw [formTextOk, List.all_eq_true] at h
  intro c hc
  exact unreserved_neSep (h c hc)

private theorem isDigit_unreserved {c : Char} (h : c.isDigit = true) : isUnreserved c = true := by
  simp [isUnreserved, h]

private theorem formTextOk_nat (n : Nat) : formTextOk (Nat.repr n) = true := by
  rw [formTextOk, Nat.toList_repr, List.all_eq_true]
  intro c hc
  exact isDigit_unreserved (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

private theorem pairs_ok {ρ : Type} (s : Schema ρ) (v : ρ) :
    ∀ p ∈ pairs s v, nameOk p.1.toList = true ∧ formTextOk p.2 = true := by
  induction s with
  | nil =>
    cases v
    simp [pairs]
  | text name rest ih =>
    cases v with
    | mk t tail =>
      intro p hp
      simp [pairs] at hp
      rcases hp with rfl | hp
      · exact ⟨name.ok, t.ok⟩
      · exact ih tail p hp
  | nat name rest ih =>
    cases v with
    | mk n tail =>
      intro p hp
      simp [pairs] at hp
      rcases hp with rfl | hp
      · exact ⟨name.ok, formTextOk_nat n⟩
      · exact ih tail p hp

/-- Decode pairs with `s`. The names must be `s`'s names, in order. -/
def decodePairs {ρ : Type} : Schema ρ → List (String × String) → Option ρ
  | .nil, [] => some ()
  | .nil, _ :: _ => none
  | .text _ _, [] => none
  | .text name rest, (n, v) :: ps =>
    if n == name.value then
      if hv : formTextOk v = true then
        (decodePairs rest ps).map fun tail => (⟨v, hv⟩, tail)
      else
        none
    else
      none
  | .nat _ _, [] => none
  | .nat name rest, (n, v) :: ps =>
    if n == name.value then
      match v.toNat? with
      | some k => (decodePairs rest ps).map fun tail => (k, tail)
      | none => none
    else
      none

theorem decode_pairs {ρ : Type} (s : Schema ρ) (v : ρ) : decodePairs s (pairs s v) = some v := by
  induction s with
  | nil =>
    cases v
    simp [pairs, decodePairs]
  | text _ rest ih =>
    cases v with
    | mk t tail =>
      simp [pairs, decodePairs, t.ok, ih]
  | nat _ rest ih =>
    cases v with
    | mk n tail =>
      simp [pairs, decodePairs, Nat.toNat?_repr, ih]

private theorem parse_value_nil (nameAcc valAcc val : List Char) (hv : ∀ c ∈ val, neSep c) :
    parsePhase (.value nameAcc valAcc) val =
      some [(String.ofList nameAcc.reverse, String.ofList (val.reverse ++ valAcc).reverse)] := by
  induction val generalizing valAcc with
  | nil => simp [parsePhase]
  | cons c val ih =>
    have hc : neSep c := hv c (by simp)
    have hv' : ∀ d ∈ val, neSep d := fun d hd => hv d (by simp [hd])
    have hstep :
        parsePhase (.value nameAcc valAcc) (c :: val) =
          parsePhase (.value nameAcc (c :: valAcc)) val := by
      simp [parsePhase, hc.1, hc.2]
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (c :: valAcc) hv'

private theorem parse_value_amp (nameAcc valAcc val cs : List Char) (hv : ∀ c ∈ val, neSep c) :
    parsePhase (.value nameAcc valAcc) (val ++ '&' :: cs) =
      (parsePhase .start cs).map fun rest =>
        (String.ofList nameAcc.reverse, String.ofList (val.reverse ++ valAcc).reverse) :: rest := by
  induction val generalizing valAcc with
  | nil => simp [parsePhase]
  | cons c val ih =>
    have hc : neSep c := hv c (by simp)
    have hv' : ∀ d ∈ val, neSep d := fun d hd => hv d (by simp [hd])
    have hstep :
        parsePhase (.value nameAcc valAcc) ((c :: val) ++ '&' :: cs) =
          parsePhase (.value nameAcc (c :: valAcc)) (val ++ '&' :: cs) := by
      simp [parsePhase, List.cons_append, hc.1, hc.2]
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (c :: valAcc) hv'

private theorem parse_name_nil (acc name val : List Char) (hn : ∀ c ∈ name, neSep c)
    (hv : ∀ c ∈ val, neSep c) :
    parsePhase (.name acc) (name ++ '=' :: val) =
      some [(String.ofList (name.reverse ++ acc).reverse, String.ofList val)] := by
  induction name generalizing acc with
  | nil => simpa [parsePhase] using parse_value_nil acc [] val hv
  | cons c name ih =>
    have hc : neSep c := hn c (by simp)
    have hn' : ∀ d ∈ name, neSep d := fun d hd => hn d (by simp [hd])
    have hstep :
        parsePhase (.name acc) ((c :: name) ++ '=' :: val) =
          parsePhase (.name (c :: acc)) (name ++ '=' :: val) := by
      simp [parsePhase, List.cons_append, hc.1, hc.2]
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (c :: acc) hn'

private theorem parse_name_amp (acc name val cs : List Char) (hn : ∀ c ∈ name, neSep c)
    (hv : ∀ c ∈ val, neSep c) :
    parsePhase (.name acc) (name ++ '=' :: val ++ '&' :: cs) =
      (parsePhase .start cs).map fun rest =>
        (String.ofList (name.reverse ++ acc).reverse, String.ofList val) :: rest := by
  induction name generalizing acc with
  | nil => simpa [parsePhase] using parse_value_amp acc [] val cs hv
  | cons c name ih =>
    have hc : neSep c := hn c (by simp)
    have hn' : ∀ d ∈ name, neSep d := fun d hd => hn d (by simp [hd])
    have hstep :
        parsePhase (.name acc) ((c :: name) ++ '=' :: val ++ '&' :: cs) =
          parsePhase (.name (c :: acc)) (name ++ '=' :: val ++ '&' :: cs) := by
      simp [parsePhase, List.cons_append, hc.1, hc.2]
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (c :: acc) hn'

private theorem parse_start_nil (n v : String) (hn : nameOk n.toList = true)
    (hv : formTextOk v = true) :
    parsePhase .start (n.toList ++ '=' :: v.toList) = some [(n, v)] := by
  have hne := nameOk_nonempty hn
  cases hlist : n.toList with
  | nil => exact absurd hlist hne
  | cons c cs =>
    have hc := nameOk_neSep hn c (by simp [hlist])
    have hcs : ∀ d ∈ cs, neSep d := fun d hd => nameOk_neSep hn d (by simp [hlist, hd])
    have hstep :
        parsePhase .start ((c :: cs) ++ '=' :: v.toList) =
          parsePhase (.name [c]) (cs ++ '=' :: v.toList) := by
      simp [parsePhase, List.cons_append, hc.1, hc.2]
    rw [hstep]
    have hgot := parse_name_nil [c] cs v.toList hcs (formText_neSep hv)
    have hnstr : n = String.singleton c ++ String.ofList cs := by
      have hback : n = String.ofList (c :: cs) := by
        symm
        simpa [hlist] using String.ofList_toList (s := n)
      simpa [String.ofList_cons] using hback
    simp [hgot, hnstr]

private theorem parse_start_amp (n v : String) (cs : List Char) (hn : nameOk n.toList = true)
    (hv : formTextOk v = true) {rest : List (String × String)}
    (hp : parsePhase .start cs = some rest) :
    parsePhase .start (n.toList ++ '=' :: v.toList ++ '&' :: cs) = some ((n, v) :: rest) := by
  have hne := nameOk_nonempty hn
  cases hlist : n.toList with
  | nil => exact absurd hlist hne
  | cons c nameCs =>
    have hc := nameOk_neSep hn c (by simp [hlist])
    have hcs : ∀ d ∈ nameCs, neSep d := fun d hd => nameOk_neSep hn d (by simp [hlist, hd])
    have hstep :
        parsePhase .start ((c :: nameCs) ++ '=' :: v.toList ++ '&' :: cs) =
          parsePhase (.name [c]) (nameCs ++ '=' :: v.toList ++ '&' :: cs) := by
      simp [parsePhase, List.cons_append, hc.1, hc.2]
    rw [hstep]
    have hgot := parse_name_amp [c] nameCs v.toList cs hcs (formText_neSep hv)
    have hnstr : n = String.singleton c ++ String.ofList nameCs := by
      have hback : n = String.ofList (c :: nameCs) := by
        symm
        simpa [hlist] using String.ofList_toList (s := n)
      simpa [String.ofList_cons] using hback
    rw [hgot]
    simp only [hp, Option.map_some, String.ofList_toList, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.reverse_reverse, String.ofList_append, String.ofList_cons,
      String.ofList_nil]
    simp [hnstr]

private theorem parse_chars (ps : List (String × String))
    (h : ∀ p ∈ ps, nameOk p.1.toList = true ∧ formTextOk p.2 = true) :
    parsePhase .start (charsPairs ps) = some ps := by
  induction ps with
  | nil => simp [charsPairs, parsePhase]
  | cons p ps ih =>
    rcases p with ⟨n, v⟩
    have hp := h (n, v) (by simp)
    have htail : ∀ q ∈ ps, nameOk q.1.toList = true ∧ formTextOk q.2 = true :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases ps with
    | nil => simpa [charsPairs, charsTail] using parse_start_nil n v hp.1 hp.2
    | cons q qs =>
      have ih' := ih htail
      simpa [charsPairs, charsTail] using
        parse_start_amp n v (charsPairs (q :: qs)) hp.1 hp.2 ih'

private theorem parse_encodePairs (ps : List (String × String))
    (h : ∀ p ∈ ps, nameOk p.1.toList = true ∧ formTextOk p.2 = true) :
    parsePairs (encodePairs ps).toList = some ps := by
  simpa [parsePairs, encodePairs_toList] using parse_chars ps h

def schemaLen {ρ : Type} : Schema ρ → Nat
  | .nil => 0
  | .text _ rest => schemaLen rest + 1
  | .nat _ rest => schemaLen rest + 1

def takePairs : Nat → List (String × String) → Option (List (String × String) × List (String × String))
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    (takePairs n xs).map fun (pre, suf) => (x :: pre, suf)

private theorem takePairs_append (pre suf : List (String × String)) :
    takePairs pre.length (pre ++ suf) = some (pre, suf) := by
  induction pre with
  | nil => simp [takePairs]
  | cons a pre ih => simp [takePairs, List.length_cons, ih]

private theorem pairs_length {ρ : Type} (s : Schema ρ) (v : ρ) :
    (pairs s v).length = schemaLen s := by
  induction s with
  | nil =>
    cases v
    simp [pairs, schemaLen]
  | text _ rest ih =>
    cases v with
    | mk _ tail => simp [pairs, schemaLen, ih]
  | nat _ rest ih =>
    cases v with
    | mk _ tail => simp [pairs, schemaLen, ih]

/-- A form POST. `handler` takes the schema's values.
`forgery` means the handler requires the anti-forgery token. -/
structure Form (Values : Type) : Type 1 where
  schema : Schema Values
  handler : Values → Html
  forgery : Bool

namespace Form

/-- The page for this handler. `token` is present exactly when `forgery` is true. -/
def page (f : Form Values) (action : String) (token : Option FormText := none)
    (_h : token.isSome = f.forgery := by rfl) : Html :=
  .el .form [⟨"method", "post"⟩, ⟨"action", action⟩] (inputs f.schema ++ forgeryInput token)

/-- Body the page would submit: the schema fields, then the token when required. -/
def bodyOf (f : Form Values) (v : Values) (token : Option FormText) : String :=
  encodePairs <|
    pairs f.schema v ++
      match token with
      | none => []
      | some t => [(forgeryName, t.value)]

private theorem token_pair_ok (t : FormText) :
    nameOk (forgeryName, t.value).1.toList = true ∧ formTextOk (forgeryName, t.value).2 = true := by
  exact ⟨forgeryName_ok, t.ok⟩

private theorem body_pairs_ok (f : Form Values) (v : Values) (token : Option FormText) :
    ∀ p ∈ pairs f.schema v ++
        match token with
        | none => []
        | some t => [(forgeryName, t.value)],
      nameOk p.1.toList = true ∧ formTextOk p.2 = true := by
  intro p hp
  simp [List.mem_append] at hp
  cases hp with
  | inl h => exact pairs_ok f.schema v p h
  | inr h =>
    cases token with
    | none => simp at h
    | some t =>
      simp at h
      subst h
      exact token_pair_ok t

/-- Run the POST handler. It checks the token exactly when `f.forgery` is true. -/
def run (f : Form Values) (token : Option FormText) (_h : token.isSome = f.forgery)
    (body : String) : Option Html :=
  match parsePairs body.toList with
  | none => none
  | some ps =>
    match takePairs (schemaLen f.schema) ps with
    | none => none
    | some (pre, suf) =>
      match decodePairs f.schema pre, f.forgery, token, suf with
      | some v, true, some t, [(n, val)] =>
        if n == forgeryName && val == t.value then some (f.handler v) else none
      | some v, false, none, [] => some (f.handler v)
      | _, _, _, _ => none

theorem fields (f : Form Values) (action : String) (token : Option FormText)
    (h : token.isSome = f.forgery) :
    f.page action token h =
        .el .form [⟨"method", "post"⟩, ⟨"action", action⟩]
          (inputs f.schema ++ forgeryInput token) ∧
      readInputs (inputs f.schema) = schemaFields f.schema :=
  ⟨rfl, read_inputs f.schema⟩

/-- The page's hidden field is the token when the handler requires one, and absent otherwise. -/
theorem emits_exactly (f : Form Values) (action : String) (token : Option FormText)
    (h : token.isSome = f.forgery) :
    f.page action token h =
        .el .form [⟨"method", "post"⟩, ⟨"action", action⟩]
          (inputs f.schema ++ forgeryInput token) ∧
      forgeryValue (inputs f.schema ++ forgeryInput token) = token.map (·.value) ∧
        (forgeryValue (inputs f.schema ++ forgeryInput token)).isSome = f.forgery := by
  refine ⟨rfl, ?_, ?_⟩
  · have hscan := forgeryValue_inputs f.schema (forgeryInput token)
    rw [hscan]
    cases token with
    | none => simp [forgeryInput, forgeryValue]
    | some t => simp [forgeryValue_token]
  · have hscan := forgeryValue_inputs f.schema (forgeryInput token)
    rw [hscan]
    cases token with
    | none =>
      simp [forgeryInput, forgeryValue]
      exact h.symm
    | some t =>
      simp [forgeryValue_token]
      exact h.symm

/-- A body built for this handler is accepted, including the token exactly when required. -/
theorem run_encode (f : Form Values) (v : Values) (token : Option FormText)
    (h : token.isSome = f.forgery) :
    f.run token h (f.bodyOf v token) = some (f.handler v) := by
  cases token with
  | none =>
    have hf : f.forgery = false := by simpa using h.symm
    have hp := parse_encodePairs (pairs f.schema v) (pairs_ok f.schema v)
    have htake := takePairs_append (pairs f.schema v) ([] : List (String × String))
    simp only [List.append_nil] at htake
    simp only [run, bodyOf, hf, List.append_nil, hp]
    rw [← pairs_length f.schema v]
    simp [htake, decode_pairs]
  | some t =>
    have hf : f.forgery = true := by simpa using h.symm
    have hp := parse_encodePairs
      (pairs f.schema v ++ [(forgeryName, t.value)]) (body_pairs_ok f v (some t))
    have htake := takePairs_append (pairs f.schema v) [(forgeryName, t.value)]
    simp only [run, bodyOf, hf, hp]
    rw [← pairs_length f.schema v]
    simp [htake, decode_pairs]

/-- Requiring a token rejects the schema body with that field omitted. -/
theorem run_omitted (f : Form Values) (v : Values) (t : FormText) (hf : f.forgery = true) :
    f.run (some t) (by simp [hf]) (encode f.schema v) = none := by
  have hp := parse_encodePairs (pairs f.schema v) (pairs_ok f.schema v)
  have htake := takePairs_append (pairs f.schema v) ([] : List (String × String))
  simp only [List.append_nil] at htake
  simp only [run, encode, hf, hp]
  rw [← pairs_length f.schema v]
  simp [htake, decode_pairs]

end Form

private def titleName : FieldName :=
  ⟨"title", by native_decide⟩

private def qtyName : FieldName :=
  ⟨"qty", by native_decide⟩

private def buy : Form (FormText × Nat × Unit) where
  schema := .text titleName (.nat qtyName .nil)
  handler := fun (title, qty, _) => .text (title.value ++ Nat.repr qty)
  forgery := false

private def guarded : Form (FormText × Nat × Unit) where
  schema := buy.schema
  handler := buy.handler
  forgery := true

private def adaTitle : FormText :=
  ⟨"Ada", by native_decide⟩

private def tok : FormText :=
  ⟨"tok", by native_decide⟩

private def buyVals : FormText × Nat × Unit :=
  (adaTitle, 2, ())

#guard schemaFields buy.schema == [("text", "title"), ("number", "qty")]
#guard readInputs (inputs buy.schema) == schemaFields buy.schema
#guard encode buy.schema buyVals == "title=Ada&qty=2"
#guard buy.run none rfl (encode buy.schema buyVals) == some (buy.handler buyVals)
#guard forgeryValue (inputs buy.schema ++ forgeryInput none) == none
#guard (forgeryValue (inputs buy.schema ++ forgeryInput none)).isSome == buy.forgery
#guard render (buy.page "/buy") ==
  "<form method=\"post\" action=\"/buy\"><input type=\"text\" name=\"title\"></input><input type=\"number\" name=\"qty\"></input></form>"
#guard guarded.run (some tok) rfl (guarded.bodyOf buyVals (some tok)) ==
  some (guarded.handler buyVals)
#guard guarded.run (some tok) rfl (encode guarded.schema buyVals) == none
#guard forgeryValue (inputs guarded.schema ++ forgeryInput (some tok)) == some "tok"
#guard (forgeryValue (inputs guarded.schema ++ forgeryInput (some tok))).isSome ==
  guarded.forgery
#guard render (guarded.page "/buy" (some tok)) ==
  "<form method=\"post\" action=\"/buy\"><input type=\"text\" name=\"title\"></input><input type=\"number\" name=\"qty\"></input><input type=\"hidden\" name=\"csrf\" value=\"tok\"></input></form>"

end Web
