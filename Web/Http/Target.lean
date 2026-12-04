/-
Origin-form request target (RFC 9112 §3.2.1): an absolute path and an optional query.
`/path` and `/path?` differ. Other request-target forms are outside this type.
-/

namespace Web.Http

def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a'.toNat ≤ c.toNat && c.toNat ≤ 'f'.toNat) ||
    ('A'.toNat ≤ c.toNat && c.toNat ≤ 'F'.toNat)

/-- `unreserved` from RFC 3986. -/
def isUnreserved (c : Char) : Bool :=
  c.isAlpha || c.isDigit || c = '-' || c = '.' || c = '_' || c = '~'

/-- `sub-delims` from RFC 3986. -/
def isSubDelim (c : Char) : Bool :=
  c = '!' || c = '$' || c = '&' || c = '\'' || c = '(' || c = ')' ||
    c = '*' || c = '+' || c = ',' || c = ';' || c = '='

/-- One character of `pchar`, excluding the `%` that introduces `pct-encoded`. -/
def isPCharAtom (c : Char) : Bool :=
  isUnreserved c || isSubDelim c || c = ':' || c = '@'

/-- `segment = *pchar`, with every `%` starting a complete hex pair. `/` ends the segment. -/
def segmentOk : List Char → Bool
  | [] => true
  | c :: cs =>
    if c == '/' then segmentOk cs
    else if c == '%' then
      match cs with
      | h1 :: h2 :: rest => isHexDigit h1 && isHexDigit h2 && segmentOk rest
      | _ => false
    else isPCharAtom c && segmentOk cs

/-- `absolute-path = 1*("/" segment)`. -/
def pathOkList : List Char → Bool
  | [] => false
  | c :: cs => c == '/' && segmentOk cs

def pathOk (s : String) : Bool :=
  pathOkList s.toList

/-- `query = *( pchar / "/" / "?" )`. -/
def queryOkList : List Char → Bool
  | [] => true
  | c :: cs =>
    if c == '/' || c == '?' then queryOkList cs
    else if c == '%' then
      match cs with
      | h1 :: h2 :: rest => isHexDigit h1 && isHexDigit h2 && queryOkList rest
      | _ => false
    else isPCharAtom c && queryOkList cs

def queryOk (s : String) : Bool :=
  queryOkList s.toList

def queryOkOpt : Option String → Bool
  | none => true
  | some q => queryOk q

/-- Absolute path plus an optional query. `none` means no `?`. -/
structure Target where
  path : String
  path_ok : pathOk path = true
  query : Option String
  query_ok : queryOkOpt query = true

namespace Target

instance : BEq Target where
  beq a b := a.path == b.path && a.query == b.query

/-- `absolute-path ["?" query]`. -/
def toString (t : Target) : String :=
  match t.query with
  | none => t.path
  | some q => t.path ++ "?" ++ q

instance : ToString Target where
  toString := toString

def of? (path : String) (query : Option String) : Option Target :=
  if hp : pathOk path = true then
    if hq : queryOkOpt query = true then
      some { path, path_ok := hp, query, query_ok := hq }
    else
      none
  else
    none

private def splitOrigin (s : String) : String × Option String :=
  let (path, rest) := s.toList.span (· != '?')
  match rest with
  | [] => (String.ofList path, none)
  | _ :: q => (String.ofList path, some (String.ofList q))

/-- Parse one origin-form string. The first `?` starts the query. -/
def ofOrigin? (s : String) : Option Target :=
  let (path, query) := splitOrigin s
  of? path query

def root : Target where
  path := "/"
  path_ok := by native_decide
  query := none
  query_ok := rfl

private theorem char_le_of_val (c : Char) {n : Nat} (hn : n ≤ 127) (h : c.val.toNat ≤ n) :
    c.toNat ≤ 127 := by
  simp only [Char.toNat] at *
  omega

private theorem isUpper_ascii (c : Char) (h : c.isUpper = true) : c.toNat ≤ 127 := by
  simp only [Char.isUpper, decide_eq_true_eq] at h
  exact char_le_of_val c (n := 'Z'.val.toNat) (by decide) ((UInt32.le_iff_toNat_le).mp h.2)

private theorem isLower_ascii (c : Char) (h : c.isLower = true) : c.toNat ≤ 127 := by
  simp only [Char.isLower, Bool.and_eq_true, decide_eq_true_eq] at h
  exact char_le_of_val c (n := 'z'.val.toNat) (by decide) ((UInt32.le_iff_toNat_le).mp h.2)

private theorem isAlpha_ascii (c : Char) (h : c.isAlpha = true) : c.toNat ≤ 127 := by
  simp only [Char.isAlpha, Bool.or_eq_true] at h
  cases h with
  | inl h => exact isUpper_ascii c h
  | inr h => exact isLower_ascii c h

private theorem isDigit_ascii (c : Char) (h : c.isDigit = true) : c.toNat ≤ 127 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact char_le_of_val c (n := '9'.val.toNat) (by decide) ((UInt32.le_iff_toNat_le).mp h.2)

private theorem lit_ascii (c d : Char) (h : c = d) (hd : d.toNat ≤ 127) : c.toNat ≤ 127 := by
  simpa [h] using hd

private theorem boolCases (c : Char) (h : isUnreserved c = true) : c.toNat ≤ 127 := by
  simp only [isUnreserved] at h
  cases ha : c.isAlpha with
  | true => exact isAlpha_ascii c ha
  | false =>
    simp only [ha, Bool.false_or] at h
    cases hd : c.isDigit with
    | true => exact isDigit_ascii c hd
    | false =>
      simp only [hd, Bool.false_or] at h
      cases hm : decide (c = '-') with
      | true => exact lit_ascii c '-' (decide_eq_true_eq.mp hm) (by decide)
      | false =>
        simp only [hm, Bool.false_or] at h
        cases hm : decide (c = '.') with
        | true => exact lit_ascii c '.' (decide_eq_true_eq.mp hm) (by decide)
        | false =>
          simp only [hm, Bool.false_or] at h
          cases hm : decide (c = '_') with
          | true => exact lit_ascii c '_' (decide_eq_true_eq.mp hm) (by decide)
          | false =>
            simp only [hm, Bool.false_or] at h
            exact lit_ascii c '~' (decide_eq_true_eq.mp h) (by decide)

private theorem isUnreserved_ascii (c : Char) (h : isUnreserved c = true) : c.toNat ≤ 127 :=
  boolCases c h

private theorem isSubDelim_ascii (c : Char) (h : isSubDelim c = true) : c.toNat ≤ 127 := by
  simp only [isSubDelim] at h
  cases hm : decide (c = '!') with
  | true => exact lit_ascii c '!' (decide_eq_true_eq.mp hm) (by decide)
  | false =>
    simp only [hm, Bool.false_or] at h
    cases hm : decide (c = '$') with
    | true => exact lit_ascii c '$' (decide_eq_true_eq.mp hm) (by decide)
    | false =>
      simp only [hm, Bool.false_or] at h
      cases hm : decide (c = '&') with
      | true => exact lit_ascii c '&' (decide_eq_true_eq.mp hm) (by decide)
      | false =>
        simp only [hm, Bool.false_or] at h
        cases hm : decide (c = '\'') with
        | true => exact lit_ascii c '\'' (decide_eq_true_eq.mp hm) (by decide)
        | false =>
          simp only [hm, Bool.false_or] at h
          cases hm : decide (c = '(') with
          | true => exact lit_ascii c '(' (decide_eq_true_eq.mp hm) (by decide)
          | false =>
            simp only [hm, Bool.false_or] at h
            cases hm : decide (c = ')') with
            | true => exact lit_ascii c ')' (decide_eq_true_eq.mp hm) (by decide)
            | false =>
              simp only [hm, Bool.false_or] at h
              cases hm : decide (c = '*') with
              | true => exact lit_ascii c '*' (decide_eq_true_eq.mp hm) (by decide)
              | false =>
                simp only [hm, Bool.false_or] at h
                cases hm : decide (c = '+') with
                | true => exact lit_ascii c '+' (decide_eq_true_eq.mp hm) (by decide)
                | false =>
                  simp only [hm, Bool.false_or] at h
                  cases hm : decide (c = ',') with
                  | true => exact lit_ascii c ',' (decide_eq_true_eq.mp hm) (by decide)
                  | false =>
                    simp only [hm, Bool.false_or] at h
                    cases hm : decide (c = ';') with
                    | true => exact lit_ascii c ';' (decide_eq_true_eq.mp hm) (by decide)
                    | false =>
                      simp only [hm, Bool.false_or] at h
                      exact lit_ascii c '=' (decide_eq_true_eq.mp h) (by decide)

private theorem isPCharAtom_ascii (c : Char) (h : isPCharAtom c = true) : c.toNat ≤ 127 := by
  simp only [isPCharAtom] at h
  cases hu : isUnreserved c with
  | true => exact isUnreserved_ascii c hu
  | false =>
    simp only [hu, Bool.false_or] at h
    cases hs : isSubDelim c with
    | true => exact isSubDelim_ascii c hs
    | false =>
      simp only [hs, Bool.false_or] at h
      cases hm : decide (c = ':') with
      | true => exact lit_ascii c ':' (decide_eq_true_eq.mp hm) (by decide)
      | false =>
        simp only [hm, Bool.false_or] at h
        exact lit_ascii c '@' (decide_eq_true_eq.mp h) (by decide)

private theorem isHexDigit_ascii (c : Char) (h : isHexDigit c = true) : c.toNat ≤ 127 := by
  simp only [isHexDigit] at h
  cases hd : c.isDigit with
  | true => exact isDigit_ascii c hd
  | false =>
    simp only [hd, Bool.false_or] at h
    cases hl : (('a'.toNat ≤ c.toNat && c.toNat ≤ 'f'.toNat) : Bool) with
    | true =>
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hl
      exact char_le_of_val c (n := 'f'.toNat) (by decide) hl.2
    | false =>
      simp only [hl, Bool.false_or] at h
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
      exact char_le_of_val c (n := 'F'.toNat) (by decide) h.2

private theorem segmentOk_ascii_len (n : Nat) (cs : List Char) (hn : cs.length ≤ n)
    (h : segmentOk cs = true) : ∀ c ∈ cs, c.toNat ≤ 127 := by
  induction n generalizing cs with
  | zero =>
    cases cs with
    | nil => intro c hc; cases hc
    | cons => simp [List.length_cons] at hn
  | succ n ih =>
    cases cs with
    | nil => intro c hc; cases hc
    | cons c cs =>
      have hlen : cs.length ≤ n := by simpa [List.length_cons] using hn
      cases hslash : (c == '/') with
      | true =>
        have hc : c = '/' := beq_iff_eq.mp hslash
        have hs : segmentOk cs = true := by
          unfold segmentOk at h
          simpa [hslash] using h
        intro d hd
        simp only [List.mem_cons] at hd
        cases hd with
        | inl he => exact lit_ascii d '/' (he.trans hc) (by decide)
        | inr hm => exact ih cs hlen hs d hm
      | false =>
        cases hpct : (c == '%') with
        | true =>
          have hc : c = '%' := beq_iff_eq.mp hpct
          cases cs with
          | nil =>
            unfold segmentOk at h
            simp [hslash, hpct] at h
          | cons h1 rest1 =>
            cases rest1 with
            | nil =>
              unfold segmentOk at h
              simp [hslash, hpct] at h
            | cons h2 rest =>
              have hand : (isHexDigit h1 = true ∧ isHexDigit h2 = true) ∧ segmentOk rest = true := by
                unfold segmentOk at h
                simpa [hslash, hpct, Bool.and_eq_true_iff] using h
              obtain ⟨⟨hh1, hh2⟩, hs⟩ := hand
              have hrest : rest.length ≤ n := by
                simp [List.length_cons] at hlen
                omega
              intro d hd
              simp only [List.mem_cons] at hd
              cases hd with
              | inl he => exact lit_ascii d '%' (he.trans hc) (by decide)
              | inr hm =>
                cases hm with
                | inl he => exact isHexDigit_ascii d (by simpa [he] using hh1)
                | inr hm =>
                  cases hm with
                  | inl he => exact isHexDigit_ascii d (by simpa [he] using hh2)
                  | inr hm => exact ih rest hrest hs d hm
        | false =>
          have hand : isPCharAtom c = true ∧ segmentOk cs = true := by
            unfold segmentOk at h
            simpa [hslash, hpct, Bool.and_eq_true_iff] using h
          obtain ⟨hp, hs⟩ := hand
          intro d hd
          simp only [List.mem_cons] at hd
          cases hd with
          | inl he => exact isPCharAtom_ascii d (by simpa [he] using hp)
          | inr hm => exact ih cs hlen hs d hm

private theorem segmentOk_ascii (cs : List Char) (h : segmentOk cs = true) :
    ∀ c ∈ cs, c.toNat ≤ 127 :=
  segmentOk_ascii_len cs.length cs (Nat.le_refl _) h

private theorem queryOkList_ascii_len (n : Nat) (cs : List Char) (hn : cs.length ≤ n)
    (h : queryOkList cs = true) : ∀ c ∈ cs, c.toNat ≤ 127 := by
  induction n generalizing cs with
  | zero =>
    cases cs with
    | nil => intro c hc; cases hc
    | cons => simp [List.length_cons] at hn
  | succ n ih =>
    cases cs with
    | nil => intro c hc; cases hc
    | cons c cs =>
      have hlen : cs.length ≤ n := by simpa [List.length_cons] using hn
      cases hmark : (c == '/' || c == '?') with
      | true =>
        have hs : queryOkList cs = true := by
          unfold queryOkList at h
          simpa [hmark] using h
        have hc : c = '/' ∨ c = '?' := by
          simp only [Bool.or_eq_true_iff, beq_iff_eq] at hmark
          exact hmark
        intro d hd
        simp only [List.mem_cons] at hd
        cases hd with
        | inl he =>
          cases hc with
          | inl hsl => exact lit_ascii d '/' (he.trans hsl) (by decide)
          | inr hsl => exact lit_ascii d '?' (he.trans hsl) (by decide)
        | inr hm => exact ih cs hlen hs d hm
      | false =>
        cases hpct : (c == '%') with
        | true =>
          have hc : c = '%' := beq_iff_eq.mp hpct
          cases cs with
          | nil =>
            unfold queryOkList at h
            simp [hmark, hpct] at h
          | cons h1 rest1 =>
            cases rest1 with
            | nil =>
              unfold queryOkList at h
              simp [hmark, hpct] at h
            | cons h2 rest =>
              have hand : (isHexDigit h1 = true ∧ isHexDigit h2 = true) ∧ queryOkList rest = true := by
                unfold queryOkList at h
                simpa [hmark, hpct, Bool.and_eq_true_iff] using h
              obtain ⟨⟨hh1, hh2⟩, hs⟩ := hand
              have hrest : rest.length ≤ n := by
                simp [List.length_cons] at hlen
                omega
              intro d hd
              simp only [List.mem_cons] at hd
              cases hd with
              | inl he => exact lit_ascii d '%' (he.trans hc) (by decide)
              | inr hm =>
                cases hm with
                | inl he => exact isHexDigit_ascii d (by simpa [he] using hh1)
                | inr hm =>
                  cases hm with
                  | inl he => exact isHexDigit_ascii d (by simpa [he] using hh2)
                  | inr hm => exact ih rest hrest hs d hm
        | false =>
          have hand : isPCharAtom c = true ∧ queryOkList cs = true := by
            unfold queryOkList at h
            simpa [hmark, hpct, Bool.and_eq_true_iff] using h
          obtain ⟨hp, hs⟩ := hand
          intro d hd
          simp only [List.mem_cons] at hd
          cases hd with
          | inl he => exact isPCharAtom_ascii d (by simpa [he] using hp)
          | inr hm => exact ih cs hlen hs d hm

private theorem queryOkList_ascii (cs : List Char) (h : queryOkList cs = true) :
    ∀ c ∈ cs, c.toNat ≤ 127 :=
  queryOkList_ascii_len cs.length cs (Nat.le_refl _) h

theorem pathOk_ascii (s : String) (h : pathOk s = true) : ∀ c ∈ s.toList, c.toNat ≤ 127 := by
  simp only [pathOk] at h
  cases hs : s.toList with
  | nil => simp [pathOkList, hs] at h
  | cons c cs =>
    simp only [pathOkList, Bool.and_eq_true, beq_iff_eq, hs] at h
    intro d hd
    have hmem : d ∈ c :: cs := by simpa [hs] using hd
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl he => exact lit_ascii d '/' (he.trans h.1) (by decide)
    | inr hm => exact segmentOk_ascii cs h.2 d hm

theorem queryOk_ascii (s : String) (h : queryOk s = true) : ∀ c ∈ s.toList, c.toNat ≤ 127 := by
  simpa [queryOk] using queryOkList_ascii s.toList h

theorem toString_ascii (t : Target) : ∀ c ∈ t.toString.toList, c.toNat ≤ 127 := by
  cases hq : t.query with
  | none =>
    simpa [toString, hq] using pathOk_ascii t.path t.path_ok
  | some q =>
    intro c hc
    have hqmark : ("?").toList = ['?'] := by decide
    have hlist : t.toString.toList = t.path.toList ++ '?' :: q.toList := by
      simp only [toString, hq, String.toList_append, hqmark]
      rw [List.append_assoc, List.singleton_append]
    rw [hlist] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | hc | hc
    · exact pathOk_ascii t.path t.path_ok c hc
    · exact lit_ascii c '?' hc (by decide)
    · have hok : queryOk q = true := by simpa [queryOkOpt, hq] using t.query_ok
      exact queryOk_ascii q hok c hc

private theorem span_loop_eq (p : Char → Bool) (as acc : List Char) :
    List.span.loop p as acc = (acc.reverse ++ as.takeWhile p, as.dropWhile p) := by
  induction as generalizing acc with
  | nil => simp [List.span.loop]
  | cons a as ih =>
    rw [List.span.loop]
    split
    · next hp =>
      rw [ih (a :: acc)]
      simp [List.takeWhile_cons_of_pos hp, List.dropWhile_cons_of_pos hp,
        List.reverse_cons, List.append_assoc]
    · next hp =>
      simp [List.takeWhile_cons_of_neg (by simpa using hp),
        List.dropWhile_cons_of_neg (by simpa using hp)]

private theorem span_eq (p : Char → Bool) (as : List Char) :
    as.span p = (as.takeWhile p, as.dropWhile p) := by
  simp [List.span, span_loop_eq p as []]

private theorem of?_parts (path : String) (query : Option String) (t : Target)
    (h : of? path query = some t) : t.path = path ∧ t.query = query := by
  simp only [of?] at h
  split at h
  · split at h
    · cases h
      simp
    · cases h
  · cases h

/-- A parsed origin-form is the canonical path and query spelling. -/
private theorem splitOrigin_eq (s : String) :
    splitOrigin s =
      match s.toList.dropWhile (· != '?') with
      | [] => (String.ofList (s.toList.takeWhile (· != '?')), none)
      | _ :: q => (String.ofList (s.toList.takeWhile (· != '?')), some (String.ofList q)) := by
  unfold splitOrigin
  rw [span_eq (· != '?') s.toList]

theorem ofOrigin?_toString (s : String) (t : Target) (h : ofOrigin? s = some t) :
    s = t.toString := by
  unfold ofOrigin? at h
  rw [splitOrigin_eq] at h
  cases hdrop : s.toList.dropWhile (· != '?') with
  | nil =>
    simp only [hdrop] at h
    obtain ⟨hp, hq⟩ := of?_parts _ _ _ h
    have htake : s.toList = s.toList.takeWhile (· != '?') := by
      simpa [hdrop] using (List.takeWhile_append_dropWhile (p := (· != '?')) (l := s.toList)).symm
    have hs : String.ofList (s.toList.takeWhile (· != '?')) = s := by
      have hlist := String.ofList_toList (s := s)
      rwa [htake] at hlist
    rw [toString, hq, hp, hs]
  | cons c q =>
    simp only [hdrop] at h
    have hcnot : (c != '?') = false := by
      have hhead := List.head?_dropWhile_not (· != '?') s.toList
      simp only [hdrop, List.head?_cons] at hhead
      exact hhead
    have hc : c = '?' := by
      cases heq : (c == '?') with
      | true => exact beq_iff_eq.mp heq
      | false => simp [bne, heq] at hcnot
    have htake : s.toList = s.toList.takeWhile (· != '?') ++ '?' :: q := by
      simpa [hdrop, hc] using (List.takeWhile_append_dropWhile (p := (· != '?')) (l := s.toList)).symm
    have hqmark : String.ofList ['?'] = "?" := by simp
    obtain ⟨hp, hq⟩ := of?_parts _ _ _ h
    have hs : String.ofList (s.toList.takeWhile (· != '?')) ++ "?" ++ String.ofList q = s := by
      have hlist := String.ofList_toList (s := s)
      rw [htake] at hlist
      rw [String.ofList_append] at hlist
      have hcons : String.ofList ('?' :: q) = "?" ++ String.ofList q := by
        rw [show '?' :: q = ['?'] ++ q by simp, String.ofList_append, hqmark]
      rw [hcons, ← String.append_assoc] at hlist
      exact hlist
    simp only [toString, hq, hp]
    exact hs.symm

theorem pathOk_absolute (s : String) (h : pathOk s = true) :
    ∃ rest, s.toList = '/' :: rest := by
  simp only [pathOk] at h
  cases hcs : s.toList with
  | nil => simp [pathOkList, hcs] at h
  | cons c rest =>
    have hc : c = '/' := by
      simp [pathOkList, hcs, beq_iff_eq] at h
      exact h.1
    exact ⟨rest, by simp [hc]⟩

#guard ofOrigin? "/search?q=1" == of? "/search" (some "q=1")
#guard ofOrigin? "/p?q?r" == of? "/p" (some "q?r")
#guard ofOrigin? "/" == some root
#guard ofOrigin? "/a/b" == of? "/a/b" none
#guard (ofOrigin? "relative").isNone
#guard (ofOrigin? "/a b").isNone
#guard (ofOrigin? "/a%2").isNone
#guard (ofOrigin? "/a%2F").isSome
#guard (of? "/ok" none).map toString == some "/ok"
#guard (of? "/ok" (some "")).map toString == some "/ok?"
#guard (of? "/ok" (some "a=b")).map toString == some "/ok?a=b"
#guard (of? "/ok" (some "a=b")).bind (ofOrigin? ∘ toString) == of? "/ok" (some "a=b")

end Target

end Web.Http
