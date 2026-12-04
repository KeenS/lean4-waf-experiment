/-
Parser and printer for the rels script language.

A script is a sequence of statements. Keywords are case-insensitive.
`:name` stays a named parameter; `$n` is positional and `$1` is index 0.
A script longer than 1 MiB is `Limits(ScriptBytes)`.
-/

import Web.Persist.Txn

namespace Web.Rel.Algebra

inductive TokKind where
  | ident (s : String)
  | kw (s : String)
  | int (n : Int)
  | dec (minor : Int) (precision scale : Nat)
  | text (s : String)
  | bytes (data : ByteArray)
  | punct (s : String)
  | eof

structure Tok where
  kind : TokKind
  line : Nat
  col : Nat

def tokIs (t : Tok) (s : String) : Bool :=
  match t.kind with
  | .kw k | .punct k => k == s
  | _ => false

def tokIdent? (t : Tok) : Option String :=
  match t.kind with
  | .ident s => some s
  | _ => none

structure Cur where
  cs : List Char
  line : Nat
  col : Nat

def keywords : List String := [
  "ALL", "AND", "AS", "BOOL", "BUT", "BY", "BYTES", "CASE", "CAST", "CHECK", "CONSTRAINT",
  "COUNT", "DATABASE", "DEC", "DELETE", "DISTINCT", "DROP", "ELSE", "END", "EQ", "EXISTS",
  "EXPLAIN", "EXTEND", "FALSE", "GROUP", "IF", "INDEX", "INSERT", "INT", "INTERSECT", "IS",
  "JOIN", "KEY", "MATCHING", "MAX", "MIN", "MINUS", "NE", "NOT", "ON", "OR", "POSSREP",
  "RELATION", "RENAME", "SET", "SORT", "STARTS_WITH", "SUBSET", "SUBSET_OF", "SUM",
  "SUMMARIZE", "SUPERSET", "SUPERSET_OF", "SYS", "TABLE_DEE", "TABLE_DUM", "TEXT", "THE",
  "THEN", "TIMES", "TO", "TOP", "TRUE", "TUPLE", "TYPE", "UNGROUP", "UNION", "UNWRAP",
  "UPDATE", "USER_VERSION", "VIEW", "WHEN", "WHERE", "WITH", "WRAP"]

def isKeyword (s : String) : Bool :=
  keywords.contains s.toUpper

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseErr (line col : Nat) (message : String) : Except RelError α :=
  .error (.parseAt line col message)

def advance (line col : Nat) (ch : Char) : Nat × Nat :=
  if ch == '\n' then (line + 1, 1) else (line, col + 1)

mutual

def lexGo (cs : List Char) (line col : Nat) (acc : List Tok) : Except RelError (List Tok) := do
  match cs with
  | [] => pure acc.reverse
  | '-' :: '-' :: after =>
    let (line1, col1) := advance line col '-'
    let (line2, col2) := advance line1 col1 '-'
    skipLine after line2 col2 acc
  | '/' :: '*' :: after =>
    let (line1, col1) := advance line col '/'
    let (line2, col2) := advance line1 col1 '*'
    skipBlock after line2 col2 acc
  | '<' :: '>' :: after =>
    let (line1, col1) := advance line col '<'
    let (line2, col2) := advance line1 col1 '>'
    lexGo after line2 col2 ({ kind := .punct "<>", line, col } :: acc)
  | '<' :: '=' :: after =>
    let (line1, col1) := advance line col '<'
    let (line2, col2) := advance line1 col1 '='
    lexGo after line2 col2 ({ kind := .punct "<=", line, col } :: acc)
  | '>' :: '=' :: after =>
    let (line1, col1) := advance line col '>'
    let (line2, col2) := advance line1 col1 '='
    lexGo after line2 col2 ({ kind := .punct ">=", line, col } :: acc)
  | '|' :: '|' :: after =>
    let (line1, col1) := advance line col '|'
    let (line2, col2) := advance line1 col1 '|'
    lexGo after line2 col2 ({ kind := .punct "||", line, col } :: acc)
  | ':' :: '=' :: after =>
    let (line1, col1) := advance line col ':'
    let (line2, col2) := advance line1 col1 '='
    lexGo after line2 col2 ({ kind := .punct ":=", line, col } :: acc)
  | ':' :: ':' :: after =>
    let (line1, col1) := advance line col ':'
    let (line2, col2) := advance line1 col1 ':'
    lexGo after line2 col2 ({ kind := .punct "::", line, col } :: acc)
  | ch :: rest =>
    let (line1, col1) := advance line col ch
    if ch == '\uFEFF' && col == 1 && line == 1 then lexGo rest line1 col1 acc
    else if ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n' then lexGo rest line1 col1 acc
    else if ch == '`' then lexName rest line1 col1 [] line col acc
    else if ch.isAlpha || ch == '_' then lexIdent rest line1 col1 line col [ch] acc
    else if ch.isDigit then lexDigits rest line1 col1 line col [ch] acc
    else if ch == '"' then lexText rest line1 col1 [] line col acc
    else if ch == '(' || ch == ')' || ch == '{' || ch == '}' || ch == ',' || ch == ';'
        || ch == '=' || ch == '<' || ch == '>' || ch == '+' || ch == '-' || ch == '*'
        || ch == '/' || ch == '.' || ch == '$' || ch == ':' then
      lexGo rest line1 col1 ({ kind := .punct (String.ofList [ch]), line, col } :: acc)
    else parseErr line col "bad character"
termination_by (cs.length, 0)

def skipLine (cs : List Char) (line col : Nat) (acc : List Tok) : Except RelError (List Tok) := do
  match cs with
  | [] => lexGo [] line col acc
  | '\n' :: rest => lexGo ('\n' :: rest) line col acc
  | ch :: rest =>
    let (line, col) := advance line col ch
    skipLine rest line col acc
termination_by (cs.length, 2)

def skipBlock (cs : List Char) (line col : Nat) (acc : List Tok) : Except RelError (List Tok) := do
  match cs with
  | [] => parseErr line col "unclosed comment"
  | '*' :: '/' :: rest =>
    let (line, col) := advance line col '*'
    let (line, col) := advance line col '/'
    lexGo rest line col acc
  | ch :: rest =>
    let (line, col) := advance line col ch
    skipBlock rest line col acc
termination_by (cs.length, 2)

def lexName (cs : List Char) (line col : Nat) (rev : List Char) (line0 col0 : Nat)
    (acc : List Tok) : Except RelError (List Tok) := do
  match cs with
  | [] => parseErr line0 col0 "unclosed name"
  | '\n' :: _ => parseErr line0 col0 "newline in a name"
  | '`' :: rest =>
    let (line, col) := advance line col '`'
    let s := String.ofList rev.reverse
    if s.isEmpty || s == "_" || s.utf8ByteSize > 64 then parseErr line0 col0 "bad name"
    else if !(s.toList.head?.any Char.isAlpha || s.toList.head? == some '_') then
      parseErr line0 col0 "bad name"
    else lexGo rest line col ({ kind := .ident s, line := line0, col := col0 } :: acc)
  | ch :: rest =>
    if ch.isAlphanum || ch == '_' then
      let (line, col) := advance line col ch
      lexName rest line col (ch :: rev) line0 col0 acc
    else parseErr line0 col0 "bad name"
termination_by (cs.length, 2)

def lexIdent (cs : List Char) (line col line0 col0 : Nat) (rev : List Char) (acc : List Tok) :
    Except RelError (List Tok) := do
  match cs with
  | ch :: rest =>
    if ch.isAlphanum || ch == '_' then
      let (line, col) := advance line col ch
      lexIdent rest line col line0 col0 (ch :: rev) acc
    else finishIdent (ch :: rest) line col line0 col0 rev acc
  | [] => finishIdent [] line col line0 col0 rev acc
termination_by (cs.length, 2)

def finishIdent (cs : List Char) (line col line0 col0 : Nat) (rev : List Char) (acc : List Tok) :
    Except RelError (List Tok) := do
  let raw := String.ofList rev.reverse
  if raw.utf8ByteSize > 64 then parseErr line0 col0 "name is too long"
  else if raw == "_" then lexGo cs line col ({ kind := .punct "_", line := line0, col := col0 } :: acc)
  else if raw.toUpper == "SYS" then
    match cs with
    | '.' :: ch :: rest =>
      if ch.isAlpha || ch == '_' then
        let (line, col) := advance line col '.'
        let (line, col) := advance line col ch
        lexSys rest line col line0 col0 [ch] acc
      else parseErr line0 col0 "`sys` is reserved"
    | _ => parseErr line0 col0 "`sys` is reserved"
  else if isKeyword raw then
    lexGo cs line col ({ kind := .kw raw.toUpper, line := line0, col := col0 } :: acc)
  else lexGo cs line col ({ kind := .ident raw, line := line0, col := col0 } :: acc)
termination_by (cs.length, 1)

def lexSys (cs : List Char) (line col line0 col0 : Nat) (rev : List Char) (acc : List Tok) :
    Except RelError (List Tok) := do
  match cs with
  | ch :: rest =>
    if ch.isAlphanum || ch == '_' then
      let (line, col) := advance line col ch
      lexSys rest line col line0 col0 (ch :: rev) acc
    else
      let s := "sys." ++ String.ofList rev.reverse
      lexGo (ch :: rest) line col ({ kind := .ident s, line := line0, col := col0 } :: acc)
  | [] =>
    let s := "sys." ++ String.ofList rev.reverse
    lexGo [] line col ({ kind := .ident s, line := line0, col := col0 } :: acc)
termination_by (cs.length, 2)

def lexDigits (cs : List Char) (line col line0 col0 : Nat) (rev : List Char) (acc : List Tok) :
    Except RelError (List Tok) := do
  match cs with
  | d :: rest =>
    if d.isDigit then
      let (line, col) := advance line col d
      lexDigits rest line col line0 col0 (d :: rev) acc
    else finishNumber (d :: rest) line col line0 col0 rev acc
  | [] => finishNumber [] line col line0 col0 rev acc
termination_by (cs.length, 2)

def finishNumber (cs : List Char) (line col line0 col0 : Nat) (rev : List Char) (acc : List Tok) :
    Except RelError (List Tok) := do
  let whole := rev.reverse
  match cs with
  | '.' :: d :: rest =>
    if d.isDigit then
      let (line, col) := advance line col '.'
      lexFrac (d :: rest) line col line0 col0 whole [] acc
    else
      let n := whole.foldl (fun n ch => n * 10 + Int.ofNat (ch.toNat - '0'.toNat)) 0
      if n > i64Max then parseErr line0 col0 "integer overflow"
      else lexGo ('.' :: d :: rest) line col ({ kind := .int n, line := line0, col := col0 } :: acc)
  | [] =>
    let n := whole.foldl (fun n ch => n * 10 + Int.ofNat (ch.toNat - '0'.toNat)) 0
    if n > i64Max then parseErr line0 col0 "integer overflow"
    else lexGo [] line col ({ kind := .int n, line := line0, col := col0 } :: acc)
  | ch :: rest =>
    let n := whole.foldl (fun n ch => n * 10 + Int.ofNat (ch.toNat - '0'.toNat)) 0
    if n > i64Max then parseErr line0 col0 "integer overflow"
    else lexGo (ch :: rest) line col ({ kind := .int n, line := line0, col := col0 } :: acc)
termination_by (cs.length, 1)

def lexFrac (cs : List Char) (line col line0 col0 : Nat) (whole fracRev : List Char)
    (acc : List Tok) : Except RelError (List Tok) := do
  match cs with
  | d :: rest =>
    if d.isDigit then
      let (line, col) := advance line col d
      lexFrac rest line col line0 col0 whole (d :: fracRev) acc
    else emitDec (d :: rest) line col line0 col0 whole fracRev acc
  | [] => emitDec [] line col line0 col0 whole fracRev acc
termination_by (cs.length, 2)

def emitDec (cs : List Char) (line col line0 col0 : Nat) (whole fracRev : List Char)
    (acc : List Tok) : Except RelError (List Tok) := do
  let frac := fracRev.reverse
  let digits := whole ++ frac
  let scale := frac.length
  let trimmed := digits.dropWhile (· == '0')
  let precision := max scale (if trimmed.isEmpty then 1 else trimmed.length)
  if precision > 38 then parseErr line0 col0 "decimal precision"
  else
    let minor := digits.foldl (fun n ch => n * 10 + Int.ofNat (ch.toNat - '0'.toNat)) 0
    lexGo cs line col
      ({ kind := .dec minor precision scale, line := line0, col := col0 } :: acc)
termination_by (cs.length, 1)

def lexText (cs : List Char) (line col : Nat) (rev : List Char) (line0 col0 : Nat)
    (acc : List Tok) : Except RelError (List Tok) := do
  match cs with
  | [] => parseErr line0 col0 "unclosed text"
  | '\n' :: _ => parseErr line0 col0 "newline in text"
  | '"' :: rest =>
    let (line, col) := advance line col '"'
    lexGo rest line col
      ({ kind := .text (String.ofList rev.reverse), line := line0, col := col0 } :: acc)
  | '\\' :: 'u' :: '{' :: after =>
    let (line, col) := advance line col '\\'
    let (line, col) := advance line col 'u'
    let (line, col) := advance line col '{'
    lexHex after line col [] rev line0 col0 acc
  | '\\' :: 'u' :: _ => parseErr line0 col0 "bad unicode"
  | '\\' :: esc :: rest =>
    let (line, col) := advance line col '\\'
    let (line, col) := advance line col esc
    match esc with
    | '\\' => lexText rest line col ('\\' :: rev) line0 col0 acc
    | '"' => lexText rest line col ('"' :: rev) line0 col0 acc
    | 'n' => lexText rest line col ('\n' :: rev) line0 col0 acc
    | 'r' => lexText rest line col ('\r' :: rev) line0 col0 acc
    | 't' => lexText rest line col ('\t' :: rev) line0 col0 acc
    | _ => parseErr line0 col0 "bad escape"
  | ch :: rest =>
    let (line, col) := advance line col ch
    lexText rest line col (ch :: rev) line0 col0 acc
termination_by (cs.length, 2)

def lexHex (cs : List Char) (line col : Nat) (hexRev rev : List Char) (line0 col0 : Nat)
    (acc : List Tok) : Except RelError (List Tok) := do
  match cs with
  | [] => parseErr line0 col0 "bad unicode"
  | '}' :: rest =>
    let hex := hexRev.reverse
    if hex.isEmpty || hex.length > 6 then parseErr line0 col0 "bad unicode"
    else
      let n := hex.foldl (fun acc ch =>
        match hexVal ch with
        | some v => acc * 16 + v
        | none => acc) 0
      let decoded := Char.ofNat n
      if decoded == '\x00' && n != 0 then parseErr line0 col0 "bad unicode"
      else
        let (line, col) := advance line col '}'
        lexText rest line col (decoded :: rev) line0 col0 acc
  | ch :: rest =>
    let (line, col) := advance line col ch
    lexHex rest line col (ch :: hexRev) rev line0 col0 acc
termination_by (cs.length, 2)

end

def lex (c : Cur) (acc : List Tok) : Except RelError (List Tok) :=
  lexGo c.cs c.line c.col acc

-- Token suffix is the termination measure. A `Cut` may keep every token.
-- An `Ate` has consumed at least one.

structure Ate (α : Type) (n : Nat) where
  val : α
  rest : List Tok
  lt : rest.length < n

structure Cut (α : Type) (n : Nat) where
  val : α
  rest : List Tok
  le : rest.length ≤ n

def asCut {α n} (a : Ate α n) : Cut α n :=
  ⟨a.val, a.rest, Nat.le_of_lt a.lt⟩

def loosen {α m n} (h : m ≤ n) (c : Cut α m) : Cut α n :=
  ⟨c.val, c.rest, Nat.le_trans c.le h⟩

def loosenA {α m n} (h : m ≤ n) (a : Ate α m) : Ate α n :=
  ⟨a.val, a.rest, Nat.lt_of_lt_of_le a.lt h⟩

def ateFromCut {α m n} (h : m < n) (c : Cut α m) : Ate α n :=
  ⟨c.val, c.rest, Nat.lt_of_le_of_lt c.le h⟩

def done {α} (v : α) (ts : List Tok) : Cut α ts.length :=
  ⟨v, ts, Nat.le_refl _⟩

def eofAt : Tok := { kind := .eof, line := 1, col := 1 }

def here (ts : List Tok) : Tok :=
  match ts with
  | [] => eofAt
  | t :: _ => t

def failAt (t : Tok) (message : String) : Except RelError α :=
  .error (.parseAt t.line t.col message)

theorem drop1 {ts : List Tok} {t : Tok} {rest : List Tok} (h : ts = t :: rest) :
    rest.length < ts.length := by
  rw [h]; simp

theorem drop2 {ts : List Tok} {a b : Tok} {rest : List Tok} (h : ts = a :: b :: rest) :
    rest.length < ts.length := by
  rw [h]; simp; omega

theorem cutSuf {α n} (c : Cut α n) (t : Tok) (rest : List Tok) (h : c.rest = t :: rest) :
    rest.length < n := by
  have hle := c.le
  rw [h] at hle
  simp at hle
  omega

def liftA {α : Type} {ts : List Tok} {t : Tok} {rest : List Tok}
    (h : ts = t :: rest) (a : Ate α rest.length) : Ate α ts.length :=
  ⟨a.val, a.rest, Nat.lt_trans a.lt (drop1 h)⟩

def liftC {α : Type} {ts : List Tok} {t : Tok} {rest : List Tok}
    (h : ts = t :: rest) (c : Cut α rest.length) : Cut α ts.length :=
  ⟨c.val, c.rest, Nat.le_trans c.le (Nat.le_of_lt (drop1 h))⟩

def eat (s : String) : (ts : List Tok) → Except RelError (Ate Unit ts.length)
  | [] => failAt eofAt s!"expected `{s}`"
  | t :: rest =>
    if tokIs t s then .ok ⟨(), rest, Nat.lt_succ_self _⟩
    else failAt t s!"expected `{s}`"

def parseIdent : (ts : List Tok) → Except RelError (Ate String ts.length)
  | [] => failAt eofAt "expected a name"
  | t :: rest =>
    match t.kind with
    | .ident s => .ok ⟨s, rest, Nat.lt_succ_self _⟩
    | _ => failAt t "expected a name"

def parseName (ts : List Tok) : Except RelError (Ate String ts.length) := do
  let a ← parseIdent ts
  if a.val == "sys" || a.val.startsWith "sys." then
    failAt (here a.rest) s!"`{a.val}` is reserved"
  else
    pure a

def parseInt : (ts : List Tok) → Except RelError (Ate Int ts.length)
  | [] => failAt eofAt "expected an integer"
  | t :: rest =>
    match t.kind with
    | .int n => .ok ⟨n, rest, Nat.lt_succ_self _⟩
    | _ => failAt t "expected an integer"

def parseNat (ts : List Tok) : Except RelError (Ate Nat ts.length) := do
  let t := here ts
  let a ← parseInt ts
  if a.val < 0 then failAt t "expected an integer" else pure ⟨a.val.toNat, a.rest, a.lt⟩

def parseText : (ts : List Tok) → Except RelError (Ate String ts.length)
  | [] => failAt eofAt "expected text"
  | t :: rest =>
    match t.kind with
    | .text s => .ok ⟨s, rest, Nat.lt_succ_self _⟩
    | _ => failAt t "expected text"

def startsTok (s : String) (ts : List Tok) : Bool :=
  match ts with
  | t :: _ => tokIs t s
  | [] => false

def huntGeneric (ts : List Tok) (depth : Nat) : Bool :=
  match ts with
  | [] => false
  | t :: rest =>
    if tokIs t "<" then huntGeneric rest (depth + 1)
    else if tokIs t ">" then
      if depth == 0 then
        match rest with
        | n :: _ => tokIs n "::"
        | _ => false
      else huntGeneric rest (depth - 1)
    else if depth == 0 && (tokIs t "," || tokIs t ">") then huntGeneric rest depth
    else if depth == 0 then false
    else huntGeneric rest depth
termination_by ts.length

def genericAhead : List Tok → Bool
  | [] => false
  | t :: rest =>
    if (tokIdent? t).isNone && !(tokIs t "<") then false
    else
      let start :=
        if tokIs t "<" then rest else
          match rest with
          | n :: rs => if tokIs n "<" then rs else []
          | [] => []
      if start.isEmpty && !(tokIs t "<") then false
      else if start.isEmpty then false else huntGeneric start 0

def peekTyped (ts : List Tok) : Bool :=
  match ts with
  | t :: n :: _ => tokIs t "{" && (tokIdent? n).isSome
  | _ => false

def cmpAhead (ts : List Tok) : Bool :=
  let t := here ts
  tokIs t "=" || tokIs t "<>" || tokIs t "<" || tokIs t "<=" || tokIs t ">"
    || tokIs t ">=" || tokIs t "STARTS_WITH" || tokIs t "IS"

def sepBy {α} (p : (us : List Tok) → Except RelError (Ate α us.length))
    (ts : List Tok) : Except RelError (Cut (List α) ts.length) := do
  let first ← p ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← sepBy p rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by ts.length

def parseRenamePair (ts : List Tok) : Except RelError (Ate (String × String) ts.length) := do
  let a ← parseIdent ts
  let mid ← eat "AS" a.rest
  let b ← parseIdent mid.rest
  pure ⟨(a.val, b.val), b.rest, Nat.lt_trans b.lt (Nat.lt_trans mid.lt a.lt)⟩

set_option hygiene false in
macro "parse_dec" : tactic =>
  `(tactic| all_goals simp_wf; all_goals (try rw [h]); all_goals (try simp only [List.length_cons]); all_goals (try omega); all_goals decreasing_tactic)

mutual

def parseTypeRef (ts : List Tok) : Except RelError (Ate TypeRef ts.length) := do
  match h : ts with
  | [] => failAt eofAt "expected a name"
  | t :: rest =>
    if tokIs t "BOOL" then pure ⟨boolTy, rest, drop1 h⟩
    else if tokIs t "INT" then pure ⟨intTy, rest, drop1 h⟩
    else if tokIs t "TEXT" then pure ⟨textTy, rest, drop1 h⟩
    else if tokIs t "BYTES" then pure ⟨bytesTy, rest, drop1 h⟩
    else if tokIs t "DEC" then
      let p1 ← eat "(" rest
      let p ← parseNat p1.rest
      let c ← eat "," p.rest
      let s ← parseNat c.rest
      let en ← eat ")" s.rest
      if p.val < 1 || p.val > 38 || s.val > p.val then failAt t "DEC precision"
      else
        pure ⟨decTy p.val s.val, en.rest,
          Nat.lt_trans en.lt (Nat.lt_trans s.lt (Nat.lt_trans c.lt (Nat.lt_trans p.lt (Nat.lt_trans p1.lt (drop1 h)))))⟩
    else if tokIs t "RELATION" then
      let br ← eat "{" rest
      have hpre : br.rest.length < ts.length := Nat.lt_trans br.lt (drop1 h)
      let attrs ← commasNameTy br.rest
      let en ← eat "}" attrs.rest
      pure ⟨.relation attrs.val, en.rest, Nat.lt_trans en.lt (Nat.lt_of_le_of_lt attrs.le hpre)⟩
    else if tokIs t "TUPLE" then
      let br ← eat "{" rest
      have hpre : br.rest.length < ts.length := Nat.lt_trans br.lt (drop1 h)
      let attrs ← commasNameTy br.rest
      let en ← eat "}" attrs.rest
      pure ⟨.tuple attrs.val, en.rest, Nat.lt_trans en.lt (Nat.lt_of_le_of_lt attrs.le hpre)⟩
    else
      let name ← parseIdent ts
      if startsTok "<" name.rest then
        have h1 : name.rest.length < ts.length := name.lt
        let args ← parseTypeArgs name.rest
        pure ⟨.named name.val args.val, args.rest, Nat.lt_trans args.lt h1⟩
      else
        pure ⟨.named name.val [], name.rest, name.lt⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseTypeArgs (ts : List Tok) : Except RelError (Ate (List TypeRef) ts.length) := do
  let op ← eat "<" ts
  have h1 : op.rest.length < ts.length := op.lt
  let args ← commasTypeRef op.rest
  let cl ← eat ">" args.rest
  pure ⟨args.val, cl.rest, Nat.lt_trans cl.lt (Nat.lt_of_le_of_lt args.le h1)⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def commasTypeRef (ts : List Tok) : Except RelError (Cut (List TypeRef) ts.length) := do
  let first ← parseTypeRef ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← commasTypeRef rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by (ts.length, 1)
decreasing_by parse_dec

def parseNameTy (ts : List Tok) : Except RelError (Ate (String × TypeRef) ts.length) := do
  let n ← parseName ts
  have h1 : n.rest.length < ts.length := n.lt
  let ty ← parseTypeRef n.rest
  pure ⟨(n.val, ty.val), ty.rest, Nat.lt_trans ty.lt h1⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def commasNameTy (ts : List Tok) : Except RelError (Cut (List (String × TypeRef)) ts.length) := do
  let first ← parseNameTy ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← commasNameTy rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by (ts.length, 1)
decreasing_by parse_dec

def parseFieldPat (ts : List Tok) : Except RelError (Ate (String × Pattern) ts.length) := do
  let name ← parseIdent ts
  if startsTok "," name.rest || startsTok "}" name.rest then
    pure ⟨(name.val, .bind name.val), name.rest, name.lt⟩
  else
    have h1 : name.rest.length < ts.length := name.lt
    let pat ← parsePattern name.rest
    pure ⟨(name.val, pat.val), pat.rest, Nat.lt_trans pat.lt h1⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def parsePattern (ts : List Tok) : Except RelError (Ate Pattern ts.length) := do
  match h : ts with
  | [] => failAt eofAt "expected a name"
  | t :: rest =>
    if tokIs t "_" then pure ⟨.wild, rest, drop1 h⟩
    else if tokIs t "TUPLE" then
      let br ← eat "{" rest
      if startsTok "}" br.rest then
        let en ← eat "}" br.rest
        pure ⟨.tuple [], en.rest, Nat.lt_trans en.lt (Nat.lt_trans br.lt (drop1 h))⟩
      else
        have hpre : br.rest.length < ts.length := Nat.lt_trans br.lt (drop1 h)
        let fields ← commasFieldPat br.rest
        let en ← eat "}" fields.rest
        pure ⟨.tuple fields.val, en.rest, Nat.lt_trans en.lt (Nat.lt_of_le_of_lt fields.le hpre)⟩
    else
      let name ← parseIdent ts
      if startsTok "<" name.rest || startsTok "::" name.rest then
        have h1 : name.rest.length < ts.length := name.lt
        let args ←
          if startsTok "<" name.rest then pure (asCut (← parseTypeArgs name.rest))
          else pure (done ([] : List TypeRef) name.rest)
        have h2 : args.rest.length < ts.length := Nat.lt_of_le_of_lt args.le h1
        let col ← eat "::" args.rest
        have h3 : col.rest.length < ts.length := Nat.lt_trans col.lt h2
        let variant ← parseIdent col.rest
        have h4 : variant.rest.length < ts.length := Nat.lt_trans variant.lt h3
        if startsTok "{" variant.rest then
          let br ← eat "{" variant.rest
          if startsTok "}" br.rest then
            let en ← eat "}" br.rest
            pure ⟨.variant name.val args.val variant.val [], en.rest,
              Nat.lt_trans en.lt (Nat.lt_trans br.lt h4)⟩
          else
            have h5 : br.rest.length < ts.length := Nat.lt_trans br.lt h4
            let fields ← commasFieldPat br.rest
            let en ← eat "}" fields.rest
            pure ⟨.variant name.val args.val variant.val fields.val, en.rest,
              Nat.lt_trans en.lt (Nat.lt_of_le_of_lt fields.le h5)⟩
        else
          pure ⟨.variant name.val args.val variant.val [], variant.rest, h4⟩
      else
        pure ⟨.bind name.val, name.rest, name.lt⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def commasFieldPat (ts : List Tok) : Except RelError (Cut (List (String × Pattern)) ts.length) := do
  let first ← parseFieldPat ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← commasFieldPat rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by (ts.length, 1)
decreasing_by parse_dec

end

def parseHeading (ts : List Tok) : Except RelError (Ate Heading ts.length) := do
  let op ← eat "{" ts
  have h1 : op.rest.length < ts.length := op.lt
  let attrs ← commasNameTy op.rest
  let cl ← eat "}" attrs.rest
  let hd ← headingOf attrs.val
  pure ⟨hd, cl.rest, Nat.lt_trans cl.lt (Nat.lt_of_le_of_lt attrs.le h1)⟩

def parseVariant (ts : List Tok) : Except RelError (Ate VariantDecl ts.length) := do
  let name ← parseIdent ts
  if startsTok "{" name.rest then
    let br ← eat "{" name.rest
    if startsTok "}" br.rest then
      let en ← eat "}" br.rest
      pure ⟨{ name := name.val, fields := [] }, en.rest,
        Nat.lt_trans en.lt (Nat.lt_trans br.lt name.lt)⟩
    else
      have h1 : br.rest.length < ts.length := Nat.lt_trans br.lt name.lt
      let fields ← commasNameTy br.rest
      let en ← eat "}" fields.rest
      pure ⟨{ name := name.val, fields := fields.val }, en.rest,
        Nat.lt_trans en.lt (Nat.lt_of_le_of_lt fields.le h1)⟩
  else
    pure ⟨{ name := name.val, fields := [] }, name.rest, name.lt⟩

def scanParen (ts : List Tok) (depth : Nat) (acc : List Tok) : List Tok × List Tok :=
  match ts with
  | [] => (acc.reverse, [])
  | t :: rest =>
    if tokIs t "(" then scanParen rest (depth + 1) (t :: acc)
    else if tokIs t ")" then
      if depth == 0 then (acc.reverse, rest)
      else scanParen rest (depth - 1) (t :: acc)
    else scanParen rest depth (t :: acc)
termination_by ts.length

def continuesRel : List Tok → Bool
  | [] => false
  | t :: rest =>
    if ["WHERE", "{", "RENAME", "EXTEND", "GROUP", "UNGROUP", "WRAP", "UNWRAP", "TOP",
        "JOIN", "TIMES", "MATCHING", "UNION", "INTERSECT", "MINUS", "EQ", "NE",
        "SUBSET_OF", "SUBSET", "SUPERSET_OF", "SUPERSET"].any (tokIs t) then true
    else if tokIs t "NOT" then
      match rest with
      | n :: _ => tokIs n "MATCHING"
      | _ => false
    else false

def looksRel (ts : List Tok) : Bool :=
  match ts with
  | [] => false
  | t :: rest =>
    if tokIs t "TABLE_DEE" || tokIs t "TABLE_DUM" || tokIs t "RELATION"
        || tokIs t "WITH" || tokIs t "SUMMARIZE" then true
    else if tokIs t "TUPLE" then
      match rest with
      | n :: _ => !(tokIs n "{")
      | [] => true
    else if tokIs t "(" then
      if _ : (scanParen rest 0 []).1.length < (t :: rest).length then
        looksRel (scanParen rest 0 []).1
      else false
    else if (tokIdent? t).isSome then continuesRel rest
    else false
termination_by ts.length

def wantRel (ts : List Tok) : Bool :=
  match ts with
  | [] => false
  | t :: rest =>
    if tokIs t "(" then
      let (inner, after) := scanParen rest 0 []
      looksRel inner ||
        match after with
        | n :: _ => tokIs n "EQ" || tokIs n "NE" || tokIs n "SUBSET_OF" || tokIs n "SUBSET"
            || tokIs n "SUPERSET_OF" || tokIs n "SUPERSET"
        | _ => false
    else looksRel (t :: rest)

inductive Statement where
  | typeDef (decl : TypeDecl)
  | rel (name : String) (heading : Heading) (keys : List (List String))
  | view (name : String) (body : RelExpr)
  | index (spec : IndexDef)
  | constraint (name : String) (pred : BoolExpr)
  | drop (kind : DropKind) (name : String)
  | rename (src dst : String)
  | userVersion (n : Int)
  | check
  | explain (inner : Statement)
  | writes (ws : List Write)
  | query (e : RelExpr)

def isIdent (ts : List Tok) : Bool :=
  match ts with
  | t :: _ => (tokIdent? t).isSome
  | [] => false

def looksParenRel (ts : List Tok) : Bool :=
  match ts with
  | _ :: rest => looksRel (scanParen rest 0 []).1
  | [] => false

mutual

def parseLet (ts : List Tok) : Except RelError (Ate RelExpr ts.length) := do
  let name ← parseIdent ts
  have h1 : name.rest.length < ts.length := name.lt
  let eq ← eat ":=" name.rest
  have h2 : eq.rest.length < ts.length := Nat.lt_trans eq.lt h1
  let value ← parseRelExpr eq.rest
  have h3 : value.rest.length < ts.length := Nat.lt_trans value.lt h2
  let colon ← eat ":" value.rest
  have h4 : colon.rest.length < ts.length := Nat.lt_trans colon.lt h3
  let body ← parseRelExpr colon.rest
  pure ⟨.letIn name.val value.val body.val, body.rest, Nat.lt_trans body.lt h4⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseUnion (left : RelExpr) (ts : List Tok) : Except RelError (Cut RelExpr ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "UNION" || tokIs t "INTERSECT" || tokIs t "MINUS" then
      let right ← parseJoin rest
      have hlt : right.rest.length < ts.length := Nat.lt_trans right.lt (drop1 h)
      let combined :=
        if tokIs t "UNION" then RelExpr.union left right.val
        else if tokIs t "INTERSECT" then RelExpr.intersect left right.val
        else RelExpr.minus left right.val
      let more ← parseUnion combined right.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else
      pure (done left ts)
  | [] => pure (done left ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseJoin (ts : List Tok) : Except RelError (Ate RelExpr ts.length) := do
  let p ← parsePostfix ts
  have hlt : p.rest.length < ts.length := p.lt
  let r ← parseJoinRest p.val p.rest
  pure (ateFromCut hlt r)
termination_by (ts.length, 5)
decreasing_by parse_dec

def parseJoinRest (left : RelExpr) (ts : List Tok) : Except RelError (Cut RelExpr ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "JOIN" || tokIs t "TIMES" || tokIs t "MATCHING" then
      let right ← parsePostfix rest
      have hlt : right.rest.length < ts.length := Nat.lt_trans right.lt (drop1 h)
      let combined :=
        if tokIs t "JOIN" then RelExpr.join left right.val
        else if tokIs t "TIMES" then RelExpr.times left right.val
        else RelExpr.matching left right.val
      let more ← parseJoinRest combined right.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else if tokIs t "NOT" then
      match h2 : rest with
      | n :: tail =>
        if tokIs n "MATCHING" then
          let right ← parsePostfix tail
          have hlt : right.rest.length < ts.length :=
            Nat.lt_trans right.lt (Nat.lt_trans (drop1 h2) (drop1 h))
          let more ← parseJoinRest (.notMatching left right.val) right.rest
          pure (loosen (Nat.le_of_lt hlt) more)
        else
          pure (done left ts)
      | [] => pure (done left ts)
    else
      pure (done left ts)
  | [] => pure (done left ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parsePostfix (ts : List Tok) : Except RelError (Ate RelExpr ts.length) := do
  if startsTok "SUMMARIZE" ts then
    parseSummarize ts
  else
    let p ← parsePrimary ts
    have hlt : p.rest.length < ts.length := p.lt
    let tail ← parseTail p.val p.rest
    pure (ateFromCut hlt tail)
termination_by (ts.length, 4)
decreasing_by parse_dec

def parseSummarize (ts : List Tok) : Except RelError (Ate RelExpr ts.length) := do
  let kw ← eat "SUMMARIZE" ts
  have h0 : kw.rest.length < ts.length := kw.lt
  let p ← parsePrimary kw.rest
  have h1 : p.rest.length < ts.length := Nat.lt_trans p.lt h0
  let tailed ← parseTail p.val p.rest
  have h2 : tailed.rest.length < ts.length := Nat.lt_of_le_of_lt tailed.le h1
  let byA ← show Except RelError (Ate (List String) ts.length) from do
    if startsTok "BY" tailed.rest then
      match hb : tailed.rest with
      | _ :: after =>
        have ha : after.length < ts.length := Nat.lt_trans (drop1 hb) h2
        let br ← eat "{" after
        have hb2 : br.rest.length < ts.length := Nat.lt_trans br.lt ha
        let names ← sepBy parseIdent br.rest
        let en ← eat "}" names.rest
        pure ⟨names.val, en.rest,
          Nat.lt_trans en.lt (Nat.lt_of_le_of_lt names.le hb2)⟩
      | [] => failAt eofAt "expected `{`"
    else
      pure ⟨([] : List String), tailed.rest, h2⟩
  have h3 : byA.rest.length < ts.length := byA.lt
  let col ← eat ":" byA.rest
  have h4 : col.rest.length < ts.length := Nat.lt_trans col.lt h3
  let br ← eat "{" col.rest
  have h5 : br.rest.length < ts.length := Nat.lt_trans br.lt h4
  let aggs ← commasAgg br.rest
  let en ← eat "}" aggs.rest
  pure ⟨.summarize tailed.val byA.val aggs.val, en.rest,
    Nat.lt_trans en.lt (Nat.lt_of_le_of_lt aggs.le h5)⟩
termination_by (ts.length, 2)
decreasing_by parse_dec

def parseTail (e : RelExpr) (ts : List Tok) : Except RelError (Cut RelExpr ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "WHERE" then
      let pred ← parseBool rest
      have hlt : pred.rest.length < ts.length := Nat.lt_of_le_of_lt pred.le (drop1 h)
      let more ← parseTail (.restrict e pred.val) pred.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else if tokIs t "RENAME" then
      let br ← eat "{" rest
      have hpre : br.rest.length < ts.length := Nat.lt_trans br.lt (drop1 h)
      let pairs ← sepBy parseRenamePair br.rest
      let en ← eat "}" pairs.rest
      have hlt : en.rest.length < ts.length :=
        Nat.lt_trans en.lt (Nat.lt_of_le_of_lt pairs.le hpre)
      let more ← parseTail (.rename e pairs.val) en.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else if tokIs t "EXTEND" then
      let br ← eat "{" rest
      have hpre : br.rest.length < ts.length := Nat.lt_trans br.lt (drop1 h)
      let items ← commasExtend br.rest
      let en ← eat "}" items.rest
      have hlt : en.rest.length < ts.length :=
        Nat.lt_trans en.lt (Nat.lt_of_le_of_lt items.le hpre)
      let more ← parseTail (.extend e items.val) en.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else if tokIs t "GROUP" then
      let br ← eat "{" rest
      have hpre : br.rest.length < ts.length := Nat.lt_trans br.lt (drop1 h)
      let cols ← sepBy parseIdent br.rest
      let en ← eat "}" cols.rest
      let as_ ← eat "AS" en.rest
      let name ← parseName as_.rest
      have hlt : name.rest.length < ts.length :=
        Nat.lt_trans name.lt (Nat.lt_trans as_.lt
          (Nat.lt_trans en.lt (Nat.lt_of_le_of_lt cols.le hpre)))
      let more ← parseTail (.group e cols.val name.val) name.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else if tokIs t "UNGROUP" then
      let name ← parseIdent rest
      have hlt : name.rest.length < ts.length := Nat.lt_trans name.lt (drop1 h)
      let more ← parseTail (.ungroup e name.val) name.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else if tokIs t "WRAP" then
      let br ← eat "{" rest
      have hpre : br.rest.length < ts.length := Nat.lt_trans br.lt (drop1 h)
      let cols ← sepBy parseIdent br.rest
      let en ← eat "}" cols.rest
      let as_ ← eat "AS" en.rest
      let name ← parseName as_.rest
      have hlt : name.rest.length < ts.length :=
        Nat.lt_trans name.lt (Nat.lt_trans as_.lt
          (Nat.lt_trans en.lt (Nat.lt_of_le_of_lt cols.le hpre)))
      let more ← parseTail (.wrap e cols.val name.val) name.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else if tokIs t "UNWRAP" then
      let name ← parseIdent rest
      have hlt : name.rest.length < ts.length := Nat.lt_trans name.lt (drop1 h)
      let more ← parseTail (.unwrap e name.val) name.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else if tokIs t "TOP" then
      have h0 : rest.length < ts.length := drop1 h
      let from_ ← parseScalar rest
      have h1 : from_.rest.length < ts.length := Nat.lt_of_le_of_lt from_.le h0
      let toA ←
        if startsTok "TO" from_.rest then
          match ht : from_.rest with
          | _ :: after =>
            have hto : after.length < ts.length := Nat.lt_trans (drop1 ht) h1
            let s ← parseScalar after
            pure (ateFromCut hto s)
          | [] => failAt eofAt "expected a scalar"
        else
          pure ⟨from_.val, from_.rest, h1⟩
      have h2 : toA.rest.length < ts.length := toA.lt
      let byk ← eat "BY" toA.rest
      have h3 : byk.rest.length < ts.length := Nat.lt_trans byk.lt h2
      let br ← eat "{" byk.rest
      have h4 : br.rest.length < ts.length := Nat.lt_trans br.lt h3
      let names ← sepBy parseIdent br.rest
      let en ← eat "}" names.rest
      have h5 : en.rest.length < ts.length :=
        Nat.lt_trans en.lt (Nat.lt_of_le_of_lt names.le h4)
      if startsTok "AS" en.rest then
        match ha : en.rest with
        | _ :: after =>
          have h6 : after.length < ts.length := Nat.lt_trans (drop1 ha) h5
          let ord ← parseName after
          have h7 : ord.rest.length < ts.length := Nat.lt_trans ord.lt h6
          let more ← parseTail (.top e from_.val toA.val names.val (some ord.val)) ord.rest
          pure (loosen (Nat.le_of_lt h7) more)
        | [] => failAt eofAt "expected a name"
      else
        let more ← parseTail (.top e from_.val toA.val names.val none) en.rest
        pure (loosen (Nat.le_of_lt h5) more)
    else if tokIs t "{" then
      if startsTok "ALL" rest then
        match ha : rest with
        | _ :: after =>
          let but ← eat "BUT" after
          have hpre : but.rest.length < ts.length :=
            Nat.lt_trans but.lt (Nat.lt_trans (drop1 ha) (drop1 h))
          let names ← sepBy parseIdent but.rest
          let en ← eat "}" names.rest
          have hlt : en.rest.length < ts.length :=
            Nat.lt_trans en.lt (Nat.lt_of_le_of_lt names.le hpre)
          let more ← parseTail (.project e (.allBut names.val)) en.rest
          pure (loosen (Nat.le_of_lt hlt) more)
        | [] => failAt eofAt "expected `BUT`"
      else
        have hpre : rest.length < ts.length := drop1 h
        let names ← sepBy parseIdent rest
        let en ← eat "}" names.rest
        have hlt : en.rest.length < ts.length :=
          Nat.lt_trans en.lt (Nat.lt_of_le_of_lt names.le hpre)
        let more ← parseTail (.project e (.only names.val)) en.rest
        pure (loosen (Nat.le_of_lt hlt) more)
    else
      pure (done e ts)
  | [] => pure (done e ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parsePrimary (ts : List Tok) : Except RelError (Ate RelExpr ts.length) := do
  if startsTok "RELATION" ts then
    parseRelation ts
  else if startsTok "SUMMARIZE" ts then
    parseSummarize ts
  else if startsTok "WITH" ts then
    match h : ts with
    | _ :: rest =>
      let e ← parseLet rest
      pure (liftA h e)
    | [] => failAt eofAt "expected a name"
  else
    match h : ts with
    | [] => failAt eofAt "expected a name"
    | t :: rest =>
      if tokIs t "TABLE_DEE" then pure ⟨.dee, rest, drop1 h⟩
      else if tokIs t "TABLE_DUM" then pure ⟨.dum, rest, drop1 h⟩
      else if tokIs t "TUPLE" then pure ⟨.current, rest, drop1 h⟩
      else if tokIs t "(" then
        let e ← parseRelExpr rest
        let cl ← eat ")" e.rest
        pure ⟨e.val, cl.rest, Nat.lt_trans cl.lt (Nat.lt_trans e.lt (drop1 h))⟩
      else
        let name ← parseIdent ts
        pure ⟨.var name.val, name.rest, name.lt⟩
termination_by (ts.length, 3)
decreasing_by parse_dec

def parseRelExpr (ts : List Tok) : Except RelError (Ate RelExpr ts.length) := do
  if startsTok "WITH" ts then
    match h : ts with
    | _ :: rest =>
      let e ← parseLet rest
      pure (liftA h e)
    | [] => failAt eofAt "expected a name"
  else
    let j ← parseJoin ts
    have hlt : j.rest.length < ts.length := j.lt
    let u ← parseUnion j.val j.rest
    pure (ateFromCut hlt u)
termination_by (ts.length, 6)
decreasing_by parse_dec

def parseRelation (ts : List Tok) : Except RelError (Ate RelExpr ts.length) := do
  let kw ← eat "RELATION" ts
  have h0 : kw.rest.length < ts.length := kw.lt
  if startsTok "{" kw.rest then
    if peekTyped kw.rest then
      let heading ← parseHeading kw.rest
      have h1 : heading.rest.length < ts.length := Nat.lt_trans heading.lt h0
      let br ← eat "{" heading.rest
      have h2 : br.rest.length < ts.length := Nat.lt_trans br.lt h1
      if startsTok "}" br.rest then
        let en ← eat "}" br.rest
        pure ⟨.literal (some heading.val) [], en.rest, Nat.lt_trans en.lt h2⟩
      else
        let rows ← commasTupleRow br.rest
        let en ← eat "}" rows.rest
        pure ⟨.literal (some heading.val) rows.val, en.rest,
          Nat.lt_trans en.lt (Nat.lt_of_le_of_lt rows.le h2)⟩
    else
      let br ← eat "{" kw.rest
      have h2 : br.rest.length < ts.length := Nat.lt_trans br.lt h0
      if startsTok "}" br.rest then
        let en ← eat "}" br.rest
        pure ⟨.literal none [], en.rest, Nat.lt_trans en.lt h2⟩
      else
        let rows ← commasTupleRow br.rest
        let en ← eat "}" rows.rest
        pure ⟨.literal none rows.val, en.rest,
          Nat.lt_trans en.lt (Nat.lt_of_le_of_lt rows.le h2)⟩
  else
    failAt (here kw.rest) "expected `{`"
termination_by (ts.length, 1)
decreasing_by parse_dec

def parseTupleRow (ts : List Tok) : Except RelError (Ate (List (String × Scalar)) ts.length) := do
  let tu ← eat "TUPLE" ts
  let br ← eat "{" tu.rest
  have hpre : br.rest.length < ts.length := Nat.lt_trans br.lt tu.lt
  if startsTok "}" br.rest then
    let en ← eat "}" br.rest
    pure ⟨[], en.rest, Nat.lt_trans en.lt hpre⟩
  else
    let fields ← commasScalarField br.rest
    let en ← eat "}" fields.rest
    pure ⟨fields.val, en.rest, Nat.lt_trans en.lt (Nat.lt_of_le_of_lt fields.le hpre)⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseAgg (ts : List Tok) : Except RelError (Ate Agg ts.length) := do
  let name ← parseName ts
  have h1 : name.rest.length < ts.length := name.lt
  let eq ← eat ":=" name.rest
  have h2 : eq.rest.length < ts.length := Nat.lt_trans eq.lt h1
  match h : eq.rest with
  | t :: rest =>
    if tokIs t "COUNT" then
      let op ← eat "(" rest
      let cl ← eat ")" op.rest
      pure ⟨.count name.val, cl.rest,
        Nat.lt_trans cl.lt (Nat.lt_trans op.lt (Nat.lt_trans (drop1 h) h2))⟩
    else if tokIs t "SUM" || tokIs t "MIN" || tokIs t "MAX" || tokIs t "AND" || tokIs t "OR" then
      let op ← eat "(" rest
      have h3 : op.rest.length < ts.length := Nat.lt_trans op.lt (Nat.lt_trans (drop1 h) h2)
      let s ← parseScalar op.rest
      have h4 : s.rest.length < ts.length := Nat.lt_of_le_of_lt s.le h3
      let cl ← eat ")" s.rest
      let agg :=
        if tokIs t "SUM" then Agg.sum name.val s.val intTy
        else if tokIs t "MIN" then Agg.min name.val s.val intTy
        else if tokIs t "MAX" then Agg.max name.val s.val intTy
        else if tokIs t "AND" then Agg.and name.val s.val
        else Agg.or name.val s.val
      pure ⟨agg, cl.rest, Nat.lt_trans cl.lt h4⟩
    else
      failAt t "expected an aggregate"
  | [] => failAt eofAt "expected an aggregate"
termination_by (ts.length, 0)
decreasing_by parse_dec

def commasAgg (ts : List Tok) : Except RelError (Cut (List Agg) ts.length) := do
  let first ← parseAgg ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← commasAgg rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by (ts.length, 1)
decreasing_by parse_dec

def parseScalarField (ts : List Tok) : Except RelError (Ate (String × Scalar) ts.length) := do
  let n ← parseIdent ts
  have h1 : n.rest.length < ts.length := n.lt
  let s ← parseScalar n.rest
  pure ⟨(n.val, s.val), s.rest, Nat.lt_of_le_of_lt s.le h1⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def commasScalarField (ts : List Tok) :
    Except RelError (Cut (List (String × Scalar)) ts.length) := do
  let first ← parseScalarField ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← commasScalarField rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by (ts.length, 1)
decreasing_by parse_dec

def parseExtendItem (ts : List Tok) :
    Except RelError (Ate (String × TypeRef × Scalar) ts.length) := do
  let n ← parseName ts
  have h1 : n.rest.length < ts.length := n.lt
  let eq ← eat ":=" n.rest
  have h2 : eq.rest.length < ts.length := Nat.lt_trans eq.lt h1
  let s ← parseScalar eq.rest
  pure ⟨(n.val, intTy, s.val), s.rest, Nat.lt_of_le_of_lt s.le h2⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def commasExtend (ts : List Tok) :
    Except RelError (Cut (List (String × TypeRef × Scalar)) ts.length) := do
  let first ← parseExtendItem ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← commasExtend rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by (ts.length, 1)
decreasing_by parse_dec

def commasTupleRow (ts : List Tok) :
    Except RelError (Cut (List (List (String × Scalar))) ts.length) := do
  let first ← parseTupleRow ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← commasTupleRow rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by (ts.length, 1)
decreasing_by parse_dec

def parseBool (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  let left ← parseAnd ts
  match h : left.rest with
  | t :: rest =>
    if tokIs t "OR" then
      have hlt : rest.length < ts.length := cutSuf left t rest h
      let right ← parseAnd rest
      have h2 : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le hlt
      let more ← parseOr (.or left.val right.val) right.rest
      pure (loosen (Nat.le_of_lt h2) more)
    else
      pure ⟨left.val, left.rest, left.le⟩
  | [] => pure ⟨left.val, left.rest, left.le⟩
termination_by (ts.length, 15)
decreasing_by parse_dec

def parseOr (left : BoolExpr) (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "OR" then
      let right ← parseAnd rest
      have hlt : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le (drop1 h)
      let more ← parseOr (.or left right.val) right.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else
      pure (done left ts)
  | [] => pure (done left ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseAnd (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  let left ← parseNot ts
  match h : left.rest with
  | t :: rest =>
    if tokIs t "AND" then
      have hlt : rest.length < ts.length := cutSuf left t rest h
      let right ← parseNot rest
      have h2 : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le hlt
      let more ← parseAndRest (.and left.val right.val) right.rest
      pure (loosen (Nat.le_of_lt h2) more)
    else
      pure ⟨left.val, left.rest, left.le⟩
  | [] => pure ⟨left.val, left.rest, left.le⟩
termination_by (ts.length, 14)
decreasing_by parse_dec

def parseAndRest (left : BoolExpr) (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "AND" then
      let right ← parseNot rest
      have hlt : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le (drop1 h)
      let more ← parseAndRest (.and left right.val) right.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else
      pure (done left ts)
  | [] => pure (done left ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseNot (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  if startsTok "NOT" ts then
    match h : ts with
    | _ :: rest =>
      let p ← parseNot rest
      pure (liftC h ⟨.not p.val, p.rest, p.le⟩)
    | [] => failAt eofAt "expected a name"
  else
    parseBoolAtom ts
termination_by (ts.length, 13)
decreasing_by parse_dec

def parseBoolAtom (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  if startsTok "(" ts && wantRel ts then
    parseRelCmp ts
  else if startsTok "(" ts then
    match h : ts with
    | _ :: rest =>
      let b ← parseBool rest
      have h1 : b.rest.length < ts.length := Nat.lt_of_le_of_lt b.le (drop1 h)
      let cl ← eat ")" b.rest
      pure ⟨b.val, cl.rest, Nat.le_of_lt (Nat.lt_trans cl.lt h1)⟩
    | [] => failAt eofAt "expected `(`"
  else if startsTok "EXISTS" ts then
    match h : ts with
    | _ :: rest =>
      let op ← eat "(" rest
      have h1 : op.rest.length < ts.length := Nat.lt_trans op.lt (drop1 h)
      let e ← parseRelExpr op.rest
      have h2 : e.rest.length < ts.length := Nat.lt_trans e.lt h1
      let cl ← eat ")" e.rest
      pure ⟨.exists_ e.val, cl.rest, Nat.le_of_lt (Nat.lt_trans cl.lt h2)⟩
    | [] => failAt eofAt "expected `EXISTS`"
  else if startsTok "CASE" ts then
    parseBoolCase ts
  else if startsTok "TRUE" ts then
    match h : ts with
    | _ :: rest =>
      let b ← afterBool (.lit true) (.lit (.bool true)) rest
      pure (liftC h b)
    | [] => failAt eofAt "expected a comparison"
  else if startsTok "FALSE" ts then
    match h : ts with
    | _ :: rest =>
      let b ← afterBool (.lit false) (.lit (.bool false)) rest
      pure (liftC h b)
    | [] => failAt eofAt "expected a comparison"
  else if wantRel ts then
    parseRelCmp ts
  else
    let left ← parseScalar ts
    match hr : left.rest with
    | t :: rest =>
      if tokIs t "STARTS_WITH" then
        have hlt : rest.length < ts.length := cutSuf left t rest hr
        let r ← parseScalar rest
        pure (loosen (Nat.le_of_lt hlt) ⟨.startsWith left.val r.val, r.rest, r.le⟩)
      else if tokIs t "IS" then
        have hlt : rest.length < ts.length := cutSuf left t rest hr
        let ty ← parseIdent rest
        have h2 : ty.rest.length < ts.length := Nat.lt_trans ty.lt hlt
        let args ←
          if startsTok "<" ty.rest then
            let a ← parseTypeArgs ty.rest
            pure (loosenA (Nat.le_of_lt h2) a)
          else
            pure ⟨([] : List TypeRef), ty.rest, h2⟩
        have h3 : args.rest.length < ts.length := args.lt
        let col ← eat "::" args.rest
        have h4 : col.rest.length < ts.length := Nat.lt_trans col.lt h3
        let variant ← parseIdent col.rest
        pure ⟨.is_ left.val ty.val args.val variant.val, variant.rest,
          Nat.le_of_lt (Nat.lt_trans variant.lt h4)⟩
      else if tokIs t "=" || tokIs t "<>" || tokIs t "<=" || tokIs t "<"
          || tokIs t ">=" || tokIs t ">" then
        have hlt : rest.length < ts.length := cutSuf left t rest hr
        let op :=
          if tokIs t "=" then CmpOp.eq
          else if tokIs t "<>" then CmpOp.ne
          else if tokIs t "<=" then CmpOp.le
          else if tokIs t "<" then CmpOp.lt
          else if tokIs t ">=" then CmpOp.ge
          else CmpOp.gt
        let r ← parseScalar rest
        pure (loosen (Nat.le_of_lt hlt) ⟨.cmp left.val op r.val, r.rest, r.le⟩)
      else
        failAt t "expected a comparison"
    | [] => failAt (here left.rest) "expected a comparison"
termination_by (ts.length, 12)
decreasing_by parse_dec

def parseRelCmp (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  let left ← parseRelExpr ts
  have h0 : left.rest.length < ts.length := left.lt
  match h : left.rest with
  | t :: rest =>
    if tokIs t "EQ" || tokIs t "=" || tokIs t "NE" || tokIs t "<>"
        || tokIs t "SUBSET_OF" || tokIs t "SUBSET"
        || tokIs t "SUPERSET_OF" || tokIs t "SUPERSET" then
      have hlt : rest.length < ts.length := Nat.lt_trans (drop1 h) h0
      let op :=
        if tokIs t "EQ" || tokIs t "=" then RelCmpOp.eq
        else if tokIs t "NE" || tokIs t "<>" then RelCmpOp.ne
        else if tokIs t "SUBSET_OF" then RelCmpOp.subsetEq
        else if tokIs t "SUBSET" then RelCmpOp.subset
        else if tokIs t "SUPERSET_OF" then RelCmpOp.supersetEq
        else RelCmpOp.superset
      let right ← parseRelExpr rest
      pure ⟨.relCmp left.val op right.val, right.rest,
        Nat.le_of_lt (Nat.lt_trans right.lt hlt)⟩
    else
      failAt t "expected a relation comparison"
  | [] => failAt (here left.rest) "expected a relation comparison"
termination_by (ts.length, 7)
decreasing_by parse_dec

def afterBool (asBool : BoolExpr) (asScalar : Scalar) (ts : List Tok) :
    Except RelError (Cut BoolExpr ts.length) := do
  if cmpAhead ts then
    parseCmpLeft asScalar ts
  else
    pure (done asBool ts)
termination_by (ts.length, 1)
decreasing_by parse_dec

def parseCmpLeft (left : Scalar) (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "STARTS_WITH" then
      let r ← parseScalar rest
      pure (loosen (Nat.le_of_lt (drop1 h)) ⟨.startsWith left r.val, r.rest, r.le⟩)
    else if tokIs t "IS" then
      let ty ← parseIdent rest
      have h1 : ty.rest.length < ts.length := Nat.lt_trans ty.lt (drop1 h)
      let args ←
        if startsTok "<" ty.rest then
          let a ← parseTypeArgs ty.rest
          pure (loosenA (Nat.le_of_lt h1) a)
        else
          pure ⟨([] : List TypeRef), ty.rest, h1⟩
      have h2 : args.rest.length < ts.length := args.lt
      let col ← eat "::" args.rest
      have h3 : col.rest.length < ts.length := Nat.lt_trans col.lt h2
      let variant ← parseIdent col.rest
      pure ⟨.is_ left ty.val args.val variant.val, variant.rest,
        Nat.le_of_lt (Nat.lt_trans variant.lt h3)⟩
    else if tokIs t "=" || tokIs t "<>" || tokIs t "<=" || tokIs t "<"
        || tokIs t ">=" || tokIs t ">" then
      let op :=
        if tokIs t "=" then CmpOp.eq
        else if tokIs t "<>" then CmpOp.ne
        else if tokIs t "<=" then CmpOp.le
        else if tokIs t "<" then CmpOp.lt
        else if tokIs t ">=" then CmpOp.ge
        else CmpOp.gt
      let r ← parseScalar rest
      pure (loosen (Nat.le_of_lt (drop1 h)) ⟨.cmp left op r.val, r.rest, r.le⟩)
    else
      failAt t "expected a comparison"
  | [] => failAt eofAt "expected a comparison"
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseBoolCase (ts : List Tok) : Except RelError (Cut BoolExpr ts.length) := do
  let kw ← eat "CASE" ts
  have h0 : kw.rest.length < ts.length := kw.lt
  let scrut ← parseScalar kw.rest
  have h1 : scrut.rest.length < ts.length := Nat.lt_of_le_of_lt scrut.le h0
  let arms ← boolArms scrut.rest
  have h2 : arms.rest.length < ts.length := Nat.lt_of_le_of_lt arms.le h1
  let en ← eat "END" arms.rest
  pure ⟨.case_ scrut.val arms.val, en.rest, Nat.le_of_lt (Nat.lt_trans en.lt h2)⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

def boolArms (ts : List Tok) : Except RelError (Cut (List CaseArm) ts.length) := do
  if startsTok "WHEN" ts then
    match h : ts with
    | _ :: rest =>
      have h0 : rest.length < ts.length := drop1 h
      let pat ← parsePattern rest
      have h1 : pat.rest.length < ts.length := Nat.lt_trans pat.lt h0
      if startsTok "IF" pat.rest then
        match hi : pat.rest with
        | _ :: after =>
          have hif : after.length < ts.length := Nat.lt_trans (drop1 hi) h1
          let g ← parseBool after
          have h2 : g.rest.length < ts.length := Nat.lt_of_le_of_lt g.le hif
          let th ← eat "THEN" g.rest
          have h3 : th.rest.length < ts.length := Nat.lt_trans th.lt h2
          let body ← parseBool th.rest
          have h4 : body.rest.length < ts.length := Nat.lt_of_le_of_lt body.le h3
          let more ← boolArms body.rest
          pure (loosen (Nat.le_of_lt h4)
            ⟨.bool pat.val (some g.val) body.val :: more.val, more.rest, more.le⟩)
        | [] => failAt eofAt "expected a name"
      else
        let th ← eat "THEN" pat.rest
        have h3 : th.rest.length < ts.length := Nat.lt_trans th.lt h1
        let body ← parseBool th.rest
        have h4 : body.rest.length < ts.length := Nat.lt_of_le_of_lt body.le h3
        let more ← boolArms body.rest
        pure (loosen (Nat.le_of_lt h4)
          ⟨.bool pat.val none body.val :: more.val, more.rest, more.le⟩)
    | [] => failAt eofAt "expected a name"
  else
    pure (done [] ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseScalar (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  if startsTok "IF" ts then
    match h : ts with
    | _ :: rest =>
      have h0 : rest.length < ts.length := drop1 h
      let cond ← parseBool rest
      have h1 : cond.rest.length < ts.length := Nat.lt_of_le_of_lt cond.le h0
      let th ← eat "THEN" cond.rest
      have h2 : th.rest.length < ts.length := Nat.lt_trans th.lt h1
      let then_ ← parseScalar th.rest
      have h3 : then_.rest.length < ts.length := Nat.lt_of_le_of_lt then_.le h2
      let el ← eat "ELSE" then_.rest
      have h4 : el.rest.length < ts.length := Nat.lt_trans el.lt h3
      let else_ ← parseScalar el.rest
      have h5 : else_.rest.length < ts.length := Nat.lt_of_le_of_lt else_.le h4
      let en ← eat "END" else_.rest
      pure ⟨.ite cond.val then_.val else_.val, en.rest, Nat.le_of_lt (Nat.lt_trans en.lt h5)⟩
    | [] => failAt eofAt "expected a scalar"
  else
    let left ← parseSum ts
    match hr : left.rest with
    | t :: rest =>
      if tokIs t "||" then
        have hlt : rest.length < ts.length := cutSuf left t rest hr
        let right ← parseSum rest
        have h2 : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le hlt
        let more ← parseConcatRest (.bin .concat left.val right.val) right.rest
        pure (loosen (Nat.le_of_lt h2) more)
      else
        pure ⟨left.val, left.rest, left.le⟩
    | [] => pure ⟨left.val, left.rest, left.le⟩
termination_by (ts.length, 11)
decreasing_by parse_dec

def parseConcatRest (left : Scalar) (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "||" then
      let right ← parseSum rest
      have hlt : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le (drop1 h)
      let more ← parseConcatRest (.bin .concat left right.val) right.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else
      pure (done left ts)
  | [] => pure (done left ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseSum (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  let left ← parseProduct ts
  match hr : left.rest with
  | t :: rest =>
    if tokIs t "+" || tokIs t "-" then
      have hlt : rest.length < ts.length := cutSuf left t rest hr
      let right ← parseProduct rest
      have h2 : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le hlt
      let combined :=
        if tokIs t "+" then Scalar.bin .add left.val right.val
        else Scalar.bin .sub left.val right.val
      let more ← parseSumRest combined right.rest
      pure (loosen (Nat.le_of_lt h2) more)
    else
      pure ⟨left.val, left.rest, left.le⟩
  | [] => pure ⟨left.val, left.rest, left.le⟩
termination_by (ts.length, 10)
decreasing_by parse_dec

def parseSumRest (left : Scalar) (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "+" || tokIs t "-" then
      let right ← parseProduct rest
      have hlt : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le (drop1 h)
      let combined :=
        if tokIs t "+" then Scalar.bin .add left right.val
        else Scalar.bin .sub left right.val
      let more ← parseSumRest combined right.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else
      pure (done left ts)
  | [] => pure (done left ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseProduct (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  let left ← parseUnary ts
  match hr : left.rest with
  | t :: rest =>
    if tokIs t "*" || tokIs t "/" then
      have hlt : rest.length < ts.length := cutSuf left t rest hr
      let right ← parseUnary rest
      have h2 : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le hlt
      let combined :=
        if tokIs t "*" then Scalar.bin .mul left.val right.val
        else Scalar.bin .div left.val right.val
      let more ← parseProductRest combined right.rest
      pure (loosen (Nat.le_of_lt h2) more)
    else
      pure ⟨left.val, left.rest, left.le⟩
  | [] => pure ⟨left.val, left.rest, left.le⟩
termination_by (ts.length, 9)
decreasing_by parse_dec

def parseProductRest (left : Scalar) (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  match h : ts with
  | t :: rest =>
    if tokIs t "*" || tokIs t "/" then
      let right ← parseUnary rest
      have hlt : right.rest.length < ts.length := Nat.lt_of_le_of_lt right.le (drop1 h)
      let combined :=
        if tokIs t "*" then Scalar.bin .mul left right.val
        else Scalar.bin .div left right.val
      let more ← parseProductRest combined right.rest
      pure (loosen (Nat.le_of_lt hlt) more)
    else
      pure (done left ts)
  | [] => pure (done left ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseUnary (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  if startsTok "-" ts then
    match h : ts with
    | _ :: rest =>
      let s ← parseUnary rest
      pure (liftC h ⟨.neg s.val, s.rest, s.le⟩)
    | [] => failAt eofAt "expected a scalar"
  else
    parseScalarPrimary ts
termination_by (ts.length, 8)
decreasing_by parse_dec

def parseScalarPrimary (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  if startsTok "CASE" ts then
    match h : ts with
    | _ :: rest =>
      have h0 : rest.length < ts.length := drop1 h
      let scrut ← parseScalar rest
      have h1 : scrut.rest.length < ts.length := Nat.lt_of_le_of_lt scrut.le h0
      let arms ← scalarArms scrut.rest
      have h2 : arms.rest.length < ts.length := Nat.lt_of_le_of_lt arms.le h1
      let en ← eat "END" arms.rest
      pure ⟨.case_ scrut.val arms.val, en.rest, Nat.le_of_lt (Nat.lt_trans en.lt h2)⟩
    | [] => failAt eofAt "expected a scalar"
  else if startsTok "THE" ts then
    match h : ts with
    | _ :: rest =>
      let op ← eat "(" rest
      have h1 : op.rest.length < ts.length := Nat.lt_trans op.lt (drop1 h)
      let s ← parseScalar op.rest
      have h2 : s.rest.length < ts.length := Nat.lt_of_le_of_lt s.le h1
      let cl ← eat ")" s.rest
      pure ⟨.the s.val, cl.rest, Nat.le_of_lt (Nat.lt_trans cl.lt h2)⟩
    | [] => failAt eofAt "expected `THE`"
  else if startsTok "CAST" ts then
    match h : ts with
    | _ :: rest =>
      let op ← eat "(" rest
      have h1 : op.rest.length < ts.length := Nat.lt_trans op.lt (drop1 h)
      let s ← parseScalar op.rest
      have h2 : s.rest.length < ts.length := Nat.lt_of_le_of_lt s.le h1
      let as_ ← eat "AS" s.rest
      have h3 : as_.rest.length < ts.length := Nat.lt_trans as_.lt h2
      let ty ← parseTypeRef as_.rest
      have h4 : ty.rest.length < ts.length := Nat.lt_trans ty.lt h3
      let cl ← eat ")" ty.rest
      pure ⟨.cast s.val ty.val, cl.rest, Nat.le_of_lt (Nat.lt_trans cl.lt h4)⟩
    | [] => failAt eofAt "expected `CAST`"
  else if startsTok "(" ts && looksParenRel ts then
    let e ← parseRelExpr ts
    pure ⟨.rel e.val, e.rest, Nat.le_of_lt e.lt⟩
  else if startsTok "(" ts then
    match h : ts with
    | _ :: rest =>
      have h0 : rest.length < ts.length := drop1 h
      let s ← parseScalar rest
      have h1 : s.rest.length < ts.length := Nat.lt_of_le_of_lt s.le h0
      let cl ← eat ")" s.rest
      pure ⟨s.val, cl.rest, Nat.le_of_lt (Nat.lt_trans cl.lt h1)⟩
    | [] => failAt eofAt "expected `(`"
  else if startsTok "$" ts then
    match h : ts with
    | _ :: rest =>
      let t := here rest
      let n ← parseNat rest
      if n.val == 0 then failAt t "`$0` does not parse"
      else pure ⟨.param (n.val - 1), n.rest, Nat.le_of_lt (Nat.lt_trans n.lt (drop1 h))⟩
    | [] => failAt eofAt "expected a scalar"
  else if startsTok ":" ts then
    match h : ts with
    | _ :: rest =>
      let name ← parseIdent rest
      pure ⟨.paramName name.val, name.rest, Nat.le_of_lt (Nat.lt_trans name.lt (drop1 h))⟩
    | [] => failAt eofAt "expected a name"
  else if startsTok "TRUE" ts then
    match h : ts with
    | _ :: rest => pure ⟨.lit (.bool true), rest, Nat.le_of_lt (drop1 h)⟩
    | [] => failAt eofAt "expected a scalar"
  else if startsTok "FALSE" ts then
    match h : ts with
    | _ :: rest => pure ⟨.lit (.bool false), rest, Nat.le_of_lt (drop1 h)⟩
    | [] => failAt eofAt "expected a scalar"
  else if startsTok "TUPLE" ts then
    match h : ts with
    | _ :: n :: rest =>
      if tokIs n "{" then
        have hpre : rest.length < ts.length := drop2 h
        if startsTok "}" rest then
          let en ← eat "}" rest
          pure ⟨.tupleLit [], en.rest, Nat.le_of_lt (Nat.lt_trans en.lt hpre)⟩
        else
          let fields ← commasScalarField rest
          let en ← eat "}" fields.rest
          pure ⟨.tupleLit fields.val, en.rest,
            Nat.le_of_lt (Nat.lt_trans en.lt (Nat.lt_of_le_of_lt fields.le hpre))⟩
      else
        pure (done (.rel .current) ts)
    | _ => pure (done (.rel .current) ts)
  else if isIdent ts then
    parseNameOrConstruct ts
  else if looksRel ts then
    let e ← parseRelExpr ts
    pure ⟨.rel e.val, e.rest, Nat.le_of_lt e.lt⟩
  else
    match h : ts with
    | t :: rest =>
      match t.kind with
      | .int n => pure ⟨.lit (.int n), rest, Nat.le_of_lt (drop1 h)⟩
      | .dec minor p s => pure ⟨.lit (.dec minor p s), rest, Nat.le_of_lt (drop1 h)⟩
      | .text s => pure ⟨.lit (.text s), rest, Nat.le_of_lt (drop1 h)⟩
      | .bytes data => pure ⟨.lit (.bytes data), rest, Nat.le_of_lt (drop1 h)⟩
      | _ => failAt t "expected a scalar"
    | [] => failAt eofAt "expected a scalar"
termination_by (ts.length, 7)
decreasing_by parse_dec

def scalarArms (ts : List Tok) : Except RelError (Cut (List CaseArm) ts.length) := do
  if startsTok "WHEN" ts then
    match h : ts with
    | _ :: rest =>
      have h0 : rest.length < ts.length := drop1 h
      let pat ← parsePattern rest
      have h1 : pat.rest.length < ts.length := Nat.lt_trans pat.lt h0
      if startsTok "IF" pat.rest then
        match hi : pat.rest with
        | _ :: after =>
          have hif : after.length < ts.length := Nat.lt_trans (drop1 hi) h1
          let g ← parseBool after
          have h2 : g.rest.length < ts.length := Nat.lt_of_le_of_lt g.le hif
          let th ← eat "THEN" g.rest
          have h3 : th.rest.length < ts.length := Nat.lt_trans th.lt h2
          let body ← parseScalar th.rest
          have h4 : body.rest.length < ts.length := Nat.lt_of_le_of_lt body.le h3
          let more ← scalarArms body.rest
          pure (loosen (Nat.le_of_lt h4)
            ⟨.scalar pat.val (some g.val) body.val :: more.val, more.rest, more.le⟩)
        | [] => failAt eofAt "expected a name"
      else
        let th ← eat "THEN" pat.rest
        have h3 : th.rest.length < ts.length := Nat.lt_trans th.lt h1
        let body ← parseScalar th.rest
        have h4 : body.rest.length < ts.length := Nat.lt_of_le_of_lt body.le h3
        let more ← scalarArms body.rest
        pure (loosen (Nat.le_of_lt h4)
          ⟨.scalar pat.val none body.val :: more.val, more.rest, more.le⟩)
    | [] => failAt eofAt "expected a name"
  else
    pure (done [] ts)
termination_by (ts.length, 0)
decreasing_by parse_dec

def parseNameOrConstruct (ts : List Tok) : Except RelError (Cut Scalar ts.length) := do
  let name ← parseIdent ts
  have h1 : name.rest.length < ts.length := name.lt
  if startsTok "(" name.rest then
    match hp : name.rest with
    | _ :: rest =>
      have h2 : rest.length < ts.length := Nat.lt_trans (drop1 hp) h1
      let arg ← parseScalar rest
      have h3 : arg.rest.length < ts.length := Nat.lt_of_le_of_lt arg.le h2
      let cl ← eat ")" arg.rest
      pure ⟨.selector name.val arg.val, cl.rest, Nat.le_of_lt (Nat.lt_trans cl.lt h3)⟩
    | [] => failAt eofAt "expected `(`"
  else if startsTok "." name.rest then
    match hp : name.rest with
    | _ :: rest =>
      let attr ← parseIdent rest
      pure ⟨.attrQ name.val attr.val, attr.rest,
        Nat.le_of_lt (Nat.lt_trans attr.lt (Nat.lt_trans (drop1 hp) h1))⟩
    | [] => failAt eofAt "expected a name"
  else if startsTok "::" name.rest || genericAhead name.rest then
    let args ←
      if startsTok "<" name.rest then
        let a ← parseTypeArgs name.rest
        pure (loosenA (Nat.le_of_lt h1) a)
      else
        pure ⟨([] : List TypeRef), name.rest, h1⟩
    have h2 : args.rest.length < ts.length := args.lt
    let col ← eat "::" args.rest
    have h3 : col.rest.length < ts.length := Nat.lt_trans col.lt h2
    let variant ← parseIdent col.rest
    have h4 : variant.rest.length < ts.length := Nat.lt_trans variant.lt h3
    if startsTok "{" variant.rest then
      let br ← eat "{" variant.rest
      if startsTok "}" br.rest then
        let en ← eat "}" br.rest
        pure ⟨.construct name.val args.val variant.val [], en.rest,
          Nat.le_of_lt (Nat.lt_trans en.lt (Nat.lt_trans br.lt h4))⟩
      else
        have h5 : br.rest.length < ts.length := Nat.lt_trans br.lt h4
        let fields ← commasScalarField br.rest
        let en ← eat "}" fields.rest
        pure ⟨.construct name.val args.val variant.val fields.val, en.rest,
          Nat.le_of_lt (Nat.lt_trans en.lt (Nat.lt_of_le_of_lt fields.le h5))⟩
    else
      pure ⟨.construct name.val args.val variant.val [], variant.rest, Nat.le_of_lt h4⟩
  else
    pure ⟨.attr name.val, name.rest, Nat.le_of_lt h1⟩
termination_by (ts.length, 0)
decreasing_by parse_dec

end

def parseOneKey (ts : List Tok) : Except RelError (Ate (List String) ts.length) := do
  let k ← eat "KEY" ts
  let br ← eat "{" k.rest
  have h1 : br.rest.length < ts.length := Nat.lt_trans br.lt k.lt
  let names ← sepBy parseName br.rest
  let en ← eat "}" names.rest
  pure ⟨names.val, en.rest, Nat.lt_trans en.lt (Nat.lt_of_le_of_lt names.le h1)⟩

def parseTypeDef (ts : List Tok) : Except RelError (Ate Statement ts.length) := do
  let kw ← eat "TYPE" ts
  let name ← parseName kw.rest
  have hname : name.rest.length < ts.length := Nat.lt_trans name.lt kw.lt
  let params ← show Except RelError (Ate (List String) ts.length) from do
    if startsTok "<" name.rest then
      let op ← eat "<" name.rest
      let ps ← sepBy parseName op.rest
      let cl ← eat ">" ps.rest
      pure ⟨ps.val, cl.rest,
        Nat.lt_trans cl.lt (Nat.lt_of_le_of_lt ps.le (Nat.lt_trans op.lt hname))⟩
    else
      pure ⟨([] : List String), name.rest, hname⟩
  if startsTok "POSSREP" params.rest then
    if !params.val.isEmpty then failAt (here params.rest) "a possrep has no parameters" else
    let pr ← eat "POSSREP" params.rest
    let br ← eat "{" pr.rest
    let rep ← parseTypeRef br.rest
    let en ← eat "}" rep.rest
    have hrep : en.rest.length < ts.length :=
      Nat.lt_trans en.lt (Nat.lt_trans rep.lt (Nat.lt_trans br.lt (Nat.lt_trans pr.lt params.lt)))
    if startsTok "CONSTRAINT" en.rest then
      match hc : en.rest with
      | _ :: after =>
        have h0 : after.length < ts.length := Nat.lt_trans (drop1 hc) hrep
        let pred ← parseBool after
        pure ⟨.typeDef (.possrep name.val rep.val (some pred.val)), pred.rest,
          Nat.lt_of_le_of_lt pred.le h0⟩
      | [] => failAt eofAt "expected a name"
    else
      pure ⟨.typeDef (.possrep name.val rep.val none), en.rest, hrep⟩
  else
    let un ← eat "UNION" params.rest
    let br ← eat "{" un.rest
    have hbr : br.rest.length < ts.length := Nat.lt_trans br.lt (Nat.lt_trans un.lt params.lt)
    let variants ← sepBy parseVariant br.rest
    let en ← eat "}" variants.rest
    have hen : en.rest.length < ts.length :=
      Nat.lt_trans en.lt (Nat.lt_of_le_of_lt variants.le hbr)
    if startsTok "CONSTRAINT" en.rest then
      match hc : en.rest with
      | _ :: after =>
        have h0 : after.length < ts.length := Nat.lt_trans (drop1 hc) hen
        let pred ← parseBool after
        pure ⟨.typeDef (.union name.val params.val variants.val (some pred.val)), pred.rest,
          Nat.lt_of_le_of_lt pred.le h0⟩
      | [] => failAt eofAt "expected a name"
    else
      pure ⟨.typeDef (.union name.val params.val variants.val none), en.rest, hen⟩

def parseRelDef (ts : List Tok) : Except RelError (Ate Statement ts.length) := do
  let kw ← eat "RELATION" ts
  let name ← parseName kw.rest
  let heading ← parseHeading name.rest
  let br ← eat "{" heading.rest
  have hbr : br.rest.length < ts.length :=
    Nat.lt_trans br.lt (Nat.lt_trans heading.lt (Nat.lt_trans name.lt kw.lt))
  let keys ← sepBy parseOneKey br.rest
  let en ← eat "}" keys.rest
  pure ⟨.rel name.val heading.val keys.val, en.rest,
    Nat.lt_trans en.lt (Nat.lt_of_le_of_lt keys.le hbr)⟩

def parseView (ts : List Tok) : Except RelError (Ate Statement ts.length) := do
  let kw ← eat "VIEW" ts
  let name ← parseName kw.rest
  let as_ ← eat "AS" name.rest
  have h0 : as_.rest.length < ts.length := Nat.lt_trans as_.lt (Nat.lt_trans name.lt kw.lt)
  let body ← parseRelExpr as_.rest
  pure ⟨.view name.val body.val, body.rest, Nat.lt_trans body.lt h0⟩

def parseIndex (ts : List Tok) : Except RelError (Ate Statement ts.length) := do
  let kw ← eat "INDEX" ts
  let name ← parseName kw.rest
  let on_ ← eat "ON" name.rest
  let rel ← parseName on_.rest
  let br ← eat "{" rel.rest
  have hbr : br.rest.length < ts.length :=
    Nat.lt_trans br.lt (Nat.lt_trans rel.lt (Nat.lt_trans on_.lt (Nat.lt_trans name.lt kw.lt)))
  let attrs ← sepBy parseName br.rest
  let en ← eat "}" attrs.rest
  have hen : en.rest.length < ts.length :=
    Nat.lt_trans en.lt (Nat.lt_of_le_of_lt attrs.le hbr)
  if startsTok "DISTINCT" en.rest then
    let d ← eat "DISTINCT" en.rest
    let by_ ← eat "BY" d.rest
    let txt ← parseText by_.rest
    pure ⟨.index { name := name.val, rel := rel.val, attrs := attrs.val, distinct := true },
      txt.rest, Nat.lt_trans txt.lt (Nat.lt_trans by_.lt (Nat.lt_trans d.lt hen))⟩
  else if startsTok "SORT" en.rest then
    let d ← eat "SORT" en.rest
    let by_ ← eat "BY" d.rest
    let txt ← parseText by_.rest
    pure ⟨.index { name := name.val, rel := rel.val, attrs := attrs.val, sort := true },
      txt.rest, Nat.lt_trans txt.lt (Nat.lt_trans by_.lt (Nat.lt_trans d.lt hen))⟩
  else
    pure ⟨.index { name := name.val, rel := rel.val, attrs := attrs.val }, en.rest, hen⟩

def parseConstraint (ts : List Tok) : Except RelError (Ate Statement ts.length) := do
  let kw ← eat "CONSTRAINT" ts
  let name ← parseName kw.rest
  have h0 : name.rest.length < ts.length := Nat.lt_trans name.lt kw.lt
  let pred ← parseBool name.rest
  pure ⟨.constraint name.val pred.val, pred.rest, Nat.lt_of_le_of_lt pred.le h0⟩

def parseDrop (ts : List Tok) : Except RelError (Ate Statement ts.length) := do
  let kw ← eat "DROP" ts
  let t := here kw.rest
  let kind ← show Except RelError (Ate DropKind ts.length) from do
    if tokIs t "RELATION" then
      let k ← eat "RELATION" kw.rest
      pure ⟨DropKind.relation, k.rest, Nat.lt_trans k.lt kw.lt⟩
    else if tokIs t "VIEW" then
      let k ← eat "VIEW" kw.rest
      pure ⟨DropKind.view, k.rest, Nat.lt_trans k.lt kw.lt⟩
    else if tokIs t "INDEX" then
      let k ← eat "INDEX" kw.rest
      pure ⟨DropKind.index, k.rest, Nat.lt_trans k.lt kw.lt⟩
    else if tokIs t "CONSTRAINT" then
      let k ← eat "CONSTRAINT" kw.rest
      pure ⟨DropKind.constraint, k.rest, Nat.lt_trans k.lt kw.lt⟩
    else if tokIs t "TYPE" then
      let k ← eat "TYPE" kw.rest
      pure ⟨DropKind.type, k.rest, Nat.lt_trans k.lt kw.lt⟩
    else
      failAt t "expected a catalog kind"
  let name ← parseName kind.rest
  pure ⟨.drop kind.val name.val, name.rest, Nat.lt_trans name.lt kind.lt⟩

def parseRename (ts : List Tok) : Except RelError (Ate Statement ts.length) := do
  let kw ← eat "RENAME" ts
  let rel ← eat "RELATION" kw.rest
  let src ← parseName rel.rest
  let to_ ← eat "TO" src.rest
  let dst ← parseName to_.rest
  pure ⟨.rename src.val dst.val, dst.rest,
    Nat.lt_trans dst.lt (Nat.lt_trans to_.lt (Nat.lt_trans src.lt (Nat.lt_trans rel.lt kw.lt)))⟩

def parseSetUser (ts : List Tok) : Except RelError (Ate Statement ts.length) := do
  let kw ← eat "SET" ts
  let uv ← eat "USER_VERSION" kw.rest
  let n ← parseInt uv.rest
  pure ⟨.userVersion n.val, n.rest, Nat.lt_trans n.lt (Nat.lt_trans uv.lt kw.lt)⟩

def parseSetItem (ts : List Tok) : Except RelError (Ate (String × Scalar) ts.length) := do
  let n ← parseName ts
  let eq ← eat ":=" n.rest
  have h1 : eq.rest.length < ts.length := Nat.lt_trans eq.lt n.lt
  let s ← parseScalar eq.rest
  pure ⟨(n.val, s.val), s.rest, Nat.lt_of_le_of_lt s.le h1⟩

def commasSet (ts : List Tok) : Except RelError (Cut (List (String × Scalar)) ts.length) := do
  let first ← parseSetItem ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← commasSet rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by ts.length

def parseWrite (ts : List Tok) : Except RelError (Ate Write ts.length) := do
  if startsTok "INSERT" ts then
    match h : ts with
    | _ :: rest =>
      let name ← parseName rest
      have h1 : name.rest.length < ts.length := Nat.lt_trans name.lt (drop1 h)
      let e ← parseRelExpr name.rest
      pure ⟨.insert name.val e.val, e.rest, Nat.lt_trans e.lt h1⟩
    | [] => failAt eofAt "expected `INSERT`"
  else if startsTok "DELETE" ts then
    match h : ts with
    | _ :: rest =>
      let name ← parseName rest
      have h1 : name.rest.length < ts.length := Nat.lt_trans name.lt (drop1 h)
      if startsTok "WHERE" name.rest then
        match hw : name.rest with
        | _ :: after =>
          have h2 : after.length < ts.length := Nat.lt_trans (drop1 hw) h1
          let pred ← parseBool after
          pure ⟨.delete name.val pred.val, pred.rest, Nat.lt_of_le_of_lt pred.le h2⟩
        | [] => failAt eofAt "expected a name"
      else
        pure ⟨.delete name.val (.lit true), name.rest, h1⟩
    | [] => failAt eofAt "expected `DELETE`"
  else if startsTok "UPDATE" ts then
    match h : ts with
    | _ :: rest =>
      let name ← parseName rest
      have h1 : name.rest.length < ts.length := Nat.lt_trans name.lt (drop1 h)
      let predA ←
        if startsTok "WHERE" name.rest then
          match hw : name.rest with
          | _ :: after =>
            have h2 : after.length < ts.length := Nat.lt_trans (drop1 hw) h1
            let pred ← parseBool after
            pure (ateFromCut h2 pred)
          | [] => failAt eofAt "expected a name"
        else
          pure ⟨(BoolExpr.lit true), name.rest, h1⟩
      have h3 : predA.rest.length < ts.length := predA.lt
      let op ← eat "(" predA.rest
      have h4 : op.rest.length < ts.length := Nat.lt_trans op.lt h3
      let sets ← commasSet op.rest
      let cl ← eat ")" sets.rest
      pure ⟨.update name.val predA.val sets.val, cl.rest,
        Nat.lt_trans cl.lt (Nat.lt_of_le_of_lt sets.le h4)⟩
    | [] => failAt eofAt "expected `UPDATE`"
  else
    let name ← parseName ts
    have h1 : name.rest.length < ts.length := name.lt
    let eq ← eat ":=" name.rest
    have h2 : eq.rest.length < ts.length := Nat.lt_trans eq.lt h1
    let e ← parseRelExpr eq.rest
    pure ⟨.assign name.val e.val, e.rest, Nat.lt_trans e.lt h2⟩

def parseWrites (ts : List Tok) : Except RelError (Cut (List Write) ts.length) := do
  let first ← parseWrite ts
  match h : first.rest with
  | t :: rest =>
    if tokIs t "," then
      have hlt : rest.length < ts.length := cutSuf (asCut first) t rest h
      let more ← parseWrites rest
      pure (loosen (Nat.le_of_lt hlt) ⟨first.val :: more.val, more.rest, more.le⟩)
    else
      pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
  | [] =>
    pure ⟨[first.val], first.rest, Nat.le_of_lt first.lt⟩
termination_by ts.length

def parseStatement (ts : List Tok) : Except RelError (Cut Statement ts.length) := do
  if startsTok "TYPE" ts then
    pure (asCut (← parseTypeDef ts))
  else if startsTok "VIEW" ts then
    pure (asCut (← parseView ts))
  else if startsTok "INDEX" ts then
    pure (asCut (← parseIndex ts))
  else if startsTok "CONSTRAINT" ts then
    pure (asCut (← parseConstraint ts))
  else if startsTok "DROP" ts then
    pure (asCut (← parseDrop ts))
  else if startsTok "RENAME" ts then
    pure (asCut (← parseRename ts))
  else if startsTok "SET" ts then
    pure (asCut (← parseSetUser ts))
  else if startsTok "CHECK" ts then
    let c ← eat "CHECK" ts
    let d ← eat "DATABASE" c.rest
    pure ⟨.check, d.rest, Nat.le_of_lt (Nat.lt_trans d.lt c.lt)⟩
  else if startsTok "EXPLAIN" ts then
    match h : ts with
    | _ :: rest =>
      have : rest.length < ts.length := drop1 h
      let s ← parseStatement rest
      pure (liftC h ⟨.explain s.val, s.rest, s.le⟩)
    | [] => failAt eofAt "expected a name"
  else if startsTok "INSERT" ts || startsTok "DELETE" ts || startsTok "UPDATE" ts then
    let ws ← parseWrites ts
    pure ⟨.writes ws.val, ws.rest, ws.le⟩
  else if startsTok "RELATION" ts then
    match ts with
    | _ :: n :: _ =>
      match n.kind with
      | .ident _ => pure (asCut (← parseRelDef ts))
      | _ =>
        let e ← parseRelExpr ts
        pure ⟨.query e.val, e.rest, Nat.le_of_lt e.lt⟩
    | _ =>
      let e ← parseRelExpr ts
      pure ⟨.query e.val, e.rest, Nat.le_of_lt e.lt⟩
  else
    match ts with
    | t :: n :: _ =>
      if (tokIdent? t).isSome && tokIs n ":=" then
        let ws ← parseWrites ts
        pure ⟨.writes ws.val, ws.rest, ws.le⟩
      else
        let e ← parseRelExpr ts
        pure ⟨.query e.val, e.rest, Nat.le_of_lt e.lt⟩
    | _ =>
      let e ← parseRelExpr ts
      pure ⟨.query e.val, e.rest, Nat.le_of_lt e.lt⟩
termination_by ts.length

def parseStatements (ts : List Tok) : Except RelError (Cut (List Statement) ts.length) := do
  if ts.isEmpty then
    pure ⟨[], ts, Nat.le_refl _⟩
  else
    let s ← parseStatement ts
    match h : s.rest with
    | t :: rest =>
      if tokIs t ";" then
        have hlt : rest.length < ts.length := cutSuf s t rest h
        let more ← parseStatements rest
        pure (loosen (Nat.le_of_lt hlt) ⟨s.val :: more.val, more.rest, more.le⟩)
      else
        failAt t "expected `;`"
    | [] =>
      failAt (here s.rest) "expected `;`"
termination_by ts.length

def parseScript (text : String) : Except RelError (List Statement) := do
  if text.utf8ByteSize > 1048576 then .error (.limits "ScriptBytes") else
  let toks ← lex { cs := text.toList, line := 1, col := 1 } []
  pure (← parseStatements toks).val

def joinS (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: ss => s ++ sep ++ joinS sep ss

def printBin : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .concat => "||"

def printCmp : CmpOp → String
  | .eq => "="
  | .ne => "<>"
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="

def printRelCmp : RelCmpOp → String
  | .eq => "EQ"
  | .ne => "NE"
  | .subsetEq => "SUBSET_OF"
  | .subset => "SUBSET"
  | .supersetEq => "SUPERSET_OF"
  | .superset => "SUPERSET"

def escape (s : String) : String :=
  let rec go : List Char → List Char
    | [] => []
    | '\\' :: rest => '\\' :: '\\' :: go rest
    | '"' :: rest => '\\' :: '"' :: go rest
    | '\n' :: rest => '\\' :: 'n' :: go rest
    | '\r' :: rest => '\\' :: 'r' :: go rest
    | '\t' :: rest => '\\' :: 't' :: go rest
    | ch :: rest => ch :: go rest
  String.ofList (go s.toList)

def hexBytes (data : ByteArray) : String :=
  let digits := "0123456789abcdef".toList
  let rec go : List Nat → List Char
    | [] => []
    | i :: rest =>
      let b := (data.get! i).toNat
      digits.getD (b / 16) '0' :: digits.getD (b % 16) '0' :: go rest
  String.ofList (go (List.range data.size))

def printDec (minor : Int) (scale : Nat) : String :=
  let neg := decide (minor < 0)
  let digits := (toString minor.natAbs).toList
  let digits :=
    if digits.length ≤ scale then List.replicate (scale - digits.length + 1) '0' ++ digits
    else digits
  let cut := digits.length - scale
  let whole := String.ofList (digits.take cut)
  let frac := String.ofList (digits.drop cut)
  let body := if scale == 0 then whole ++ ".0" else whole ++ "." ++ frac
  if neg then "-" ++ body else body

mutual

def printType : TypeRef → String
  | .named "Bool" [] => "BOOL"
  | .named "Int" [] => "INT"
  | .named "Text" [] => "TEXT"
  | .named "Bytes" [] => "BYTES"
  | .named name [] =>
    if name.startsWith "Dec(" && name.endsWith ")" then
      "DEC" ++ name.drop 3
    else name
  | .named name args => s!"{name}<{joinS ", " (printTypeArgs args)}>"
  | .relation attrs => s!"RELATION \{{joinS ", " (printAttrTypes attrs)}}"
  | .tuple attrs => s!"TUPLE \{{joinS ", " (printAttrTypes attrs)}}"
termination_by t => sizeOf t

def printTypeArgs : List TypeRef → List String
  | [] => []
  | t :: rest => printType t :: printTypeArgs rest
termination_by ts => sizeOf ts

def printAttrTypes : List (String × TypeRef) → List String
  | [] => []
  | (n, ty) :: rest => s!"{n} {printType ty}" :: printAttrTypes rest
termination_by xs => sizeOf xs

def printValue : Value → String
  | .bool true => "TRUE"
  | .bool false => "FALSE"
  | .int n => if decide (n < 0) then s!"(-{toString n.natAbs})" else toString n
  | .text s => "\"" ++ escape s ++ "\""
  | .bytes data => "X'" ++ hexBytes data ++ "'"
  | .dec minor _ scale => printDec minor scale
  | .nominal name rep => s!"{name}({printValue rep})"
  | .sum name args variant fields =>
    let head := if args.isEmpty then name else s!"{name}<{joinS ", " (printTypeArgs args)}>"
    let body :=
      if fields.isEmpty then ""
      else " {" ++ joinS ", " (printNamedValues fields) ++ "}"
    s!"{head}::{variant}{body}"
  | .tuple slots =>
    "TUPLE {" ++ joinS ", " (printNamedValues slots) ++ "}"
  | .relation h rows =>
    s!"RELATION {printHeading h} \{{joinS ", " (printValueRows h rows)}}"
termination_by v => sizeOf v

def printNamedValues : List (String × Value) → List String
  | [] => []
  | (n, v) :: rest => s!"{n} {printValue v}" :: printNamedValues rest
termination_by xs => sizeOf xs

def printValueRows (h : Heading) (rows : List (List Value)) : List String :=
  match rows with
  | [] => []
  | row :: rest =>
    ("TUPLE {" ++ joinS ", " (printFields h.attrs row) ++ "}") :: printValueRows h rest
termination_by sizeOf rows

def printFields (attrs : List (String × TypeRef)) (row : List Value) : List String :=
  match attrs, row with
  | (n, _) :: as, v :: vs => s!"{n} {printValue v}" :: printFields as vs
  | _, _ => []
termination_by sizeOf row

def printScalar : Scalar → String
  | .attr name => name
  | .attrQ qual name => s!"{qual}.{name}"
  | .lit v => printValue v
  | .param index => s!"${index + 1}"
  | .paramName name => s!":{name}"
  | .neg arg => s!"(-{printScalar arg})"
  | .bin op a b => s!"({printScalar a} {printBin op} {printScalar b})"
  | .ite c a b => s!"(IF {printBool c} THEN {printScalar a} ELSE {printScalar b} END)"
  | .selector ty arg => s!"{ty}({printScalar arg})"
  | .the arg => s!"THE({printScalar arg})"
  | .cast arg ty => s!"CAST({printScalar arg} AS {printType ty})"
  | .construct ty args variant fields =>
    let head := if args.isEmpty then ty else s!"{ty}<{joinS ", " (printTypeArgs args)}>"
    let body :=
      if fields.isEmpty then ""
      else " {" ++ joinS ", " (printNamedScalars fields) ++ "}"
    s!"{head}::{variant}{body}"
  | .case_ scrutinee arms =>
    "CASE " ++ printScalar scrutinee ++ " " ++ joinS " " (printArms arms) ++ " END"
  | .tupleLit fields =>
    "TUPLE {" ++ joinS ", " (printNamedScalars fields) ++ "}"
  | .rel body => s!"({printRel body})"
termination_by s => sizeOf s

def printNamedScalars : List (String × Scalar) → List String
  | [] => []
  | (n, s) :: rest => s!"{n} {printScalar s}" :: printNamedScalars rest
termination_by xs => sizeOf xs

def printBool : BoolExpr → String
  | .lit true => "TRUE"
  | .lit false => "FALSE"
  | .not p => s!"(NOT {printBool p})"
  | .and p q => s!"({printBool p} AND {printBool q})"
  | .or p q => s!"({printBool p} OR {printBool q})"
  | .cmp a op b => s!"{printScalar a} {printCmp op} {printScalar b}"
  | .relCmp a op b => s!"{printRel a} {printRelCmp op} {printRel b}"
  | .exists_ body => s!"EXISTS ({printRel body})"
  | .startsWith a b => s!"{printScalar a} STARTS_WITH {printScalar b}"
  | .is_ s ty args variant =>
    let argsS := if args.isEmpty then "" else s!"<{joinS ", " (printTypeArgs args)}>"
    s!"{printScalar s} IS {ty}{argsS}::{variant}"
  | .case_ s arms =>
    "CASE " ++ printScalar s ++ " " ++ joinS " " (printArms arms) ++ " END"
termination_by b => sizeOf b

def printRel : RelExpr → String
  | .var name => name
  | .dee => "TABLE_DEE"
  | .dum => "TABLE_DUM"
  | .current => "TUPLE"
  | .literal heading rows =>
    let head := match heading with
      | some h => printHeading h ++ " "
      | none => ""
    s!"RELATION {head}\{{joinS ", " (printLitRows rows)}}"
  | .letIn name value body => s!"(WITH {name} := {printRel value} : {printRel body})"
  | .project input (.only names) => s!"({printRel input} \{{joinS ", " names}})"
  | .project input (.allBut names) => s!"({printRel input} \{{"ALL BUT " ++ joinS ", " names}})"
  | .rename input pairs =>
    s!"({printRel input} RENAME \{{joinS ", " (pairs.map fun (a, b) => s!"{a} AS {b}")}})"
  | .restrict input pred => s!"({printRel input} WHERE {printBool pred})"
  | .join a b => s!"({printRel a} JOIN {printRel b})"
  | .times a b => s!"({printRel a} TIMES {printRel b})"
  | .union a b => s!"({printRel a} UNION {printRel b})"
  | .minus a b => s!"({printRel a} MINUS {printRel b})"
  | .intersect a b => s!"({printRel a} INTERSECT {printRel b})"
  | .matching a b => s!"({printRel a} MATCHING {printRel b})"
  | .notMatching a b => s!"({printRel a} NOT MATCHING {printRel b})"
  | .extend input items =>
    s!"({printRel input} EXTEND \{{joinS ", " (printExtendItems items)}})"
  | .summarize input byAttrs aggs =>
    let byClause := if byAttrs.isEmpty then "" else s!" BY \{{joinS ", " byAttrs}}"
    s!"(SUMMARIZE {printRel input}{byClause} : \{{joinS ", " (printAggs aggs)}})"
  | .group input cols asName => s!"({printRel input} GROUP \{{joinS ", " cols}} AS {asName})"
  | .ungroup input attr => s!"({printRel input} UNGROUP {attr})"
  | .wrap input cols asName => s!"({printRel input} WRAP \{{joinS ", " cols}} AS {asName})"
  | .unwrap input attr => s!"({printRel input} UNWRAP {attr})"
  | .top input from_ to_ byAttrs ord =>
    let asName := match ord with
      | some n => s!" AS {n}"
      | none => ""
    s!"({printRel input} TOP {printScalar from_} TO {printScalar to_} BY \{{joinS ", " byAttrs}}{asName})"
termination_by e => sizeOf e

def printLitRows : List (List (String × Scalar)) → List String
  | [] => []
  | row :: rest =>
    ("TUPLE {" ++ joinS ", " (printNamedScalars row) ++ "}") :: printLitRows rest
termination_by rows => sizeOf rows

def printExtendItems : List (String × TypeRef × Scalar) → List String
  | [] => []
  | (n, _, s) :: rest => s!"{n} := {printScalar s}" :: printExtendItems rest
termination_by xs => sizeOf xs

def printArm : CaseArm → String
  | .scalar pat guard body =>
    let g := match guard with | some p => s!" IF {printBool p}" | none => ""
    s!"WHEN {printPat pat}{g} THEN {printScalar body}"
  | .bool pat guard body =>
    let g := match guard with | some p => s!" IF {printBool p}" | none => ""
    s!"WHEN {printPat pat}{g} THEN {printBool body}"
termination_by a => sizeOf a

def printArms : List CaseArm → List String
  | [] => []
  | arm :: rest => printArm arm :: printArms rest
termination_by xs => sizeOf xs

def printHeading (h : Heading) : String :=
  "{" ++ joinS ", " (printAttrTypes h.attrs) ++ "}"

def printAgg : Agg → String
  | .count name => s!"{name} := COUNT()"
  | .sum name arg _ => s!"{name} := SUM({printScalar arg})"
  | .min name arg _ => s!"{name} := MIN({printScalar arg})"
  | .max name arg _ => s!"{name} := MAX({printScalar arg})"
  | .and name arg => s!"{name} := AND({printScalar arg})"
  | .or name arg => s!"{name} := OR({printScalar arg})"
termination_by a => sizeOf a

def printAggs : List Agg → List String
  | [] => []
  | agg :: rest => printAgg agg :: printAggs rest
termination_by xs => sizeOf xs

def printPat : Pattern → String
  | .wild => "_"
  | .bind name => name
  | .variant ty args variant fields =>
    let argsS := if args.isEmpty then "" else s!"<{joinS ", " (printTypeArgs args)}>"
    let body :=
      if fields.isEmpty then ""
      else " {" ++ joinS ", " (printPatFields fields) ++ "}"
    s!"{ty}{argsS}::{variant}{body}"
  | .tuple fields =>
    "TUPLE {" ++ joinS ", " (printPatFields fields) ++ "}"
termination_by p => sizeOf p

def printPatFields : List (String × Pattern) → List String
  | [] => []
  | (n, p) :: rest => s!"{n} {printPat p}" :: printPatFields rest
termination_by xs => sizeOf xs

end

def printRow (h : Heading) (row : List Value) : String :=
  "TUPLE {" ++ joinS ", " (printFields h.attrs row) ++ "}"

def printDecl (decl : TypeDecl) : String :=
  match decl with
  | .possrep name rep constraint =>
    let c := match constraint with
      | some p => s!" CONSTRAINT {printBool p}"
      | none => ""
    s!"TYPE {name} POSSREP \{{printType rep}}{c};"
  | .union name params variants constraint =>
    let ps := if params.isEmpty then "" else s!"<{joinS ", " params}>"
    let vs := variants.map fun v =>
      if v.fields.isEmpty then v.name
      else s!"{v.name} \{{joinS ", " (v.fields.map fun (n, ty) => s!"{n} {printType ty}")}}"
    let c := match constraint with
      | some p => s!" CONSTRAINT {printBool p}"
      | none => ""
    s!"TYPE {name}{ps} UNION \{{joinS ", " vs}}{c};"

def printKeys (keys : List (List String)) : String :=
  "{" ++ joinS ", " (keys.map fun k => s!"KEY \{{joinS ", " k}}") ++ "}"

/-- Logical dump. `USER_VERSION` is not part of it. -/
def printCatalog (cat : Catalog) : String :=
  let types := cat.types.reverse.map printDecl
  let rels := cat.db.vars.reverse.map fun (name, v) =>
    s!"RELATION {name} {printHeading v.body.heading} {printKeys (keySets v)};"
  let views := cat.views.reverse.map fun (name, body) =>
    s!"VIEW {name} AS {printRel body};"
  let indexes := cat.indexes.reverse.map fun info =>
    let clause :=
      if info.spec.distinct then " DISTINCT BY \"HASH\""
      else if info.spec.sort then " SORT BY \"BTREE\""
      else ""
    s!"INDEX {info.spec.name} ON {info.spec.rel} \{{joinS ", " info.spec.attrs}}{clause};"
  let inserts := cat.db.vars.reverse.filterMap fun (name, v) =>
    if v.body.tuples.isEmpty then none
    else some s!"INSERT {name} RELATION {printHeading v.body.heading} \{{joinS ", "
      (v.body.tuples.map (printRow v.body.heading))}};"
  let incs := cat.inclusions.reverse.map fun c =>
    s!"CONSTRAINT {c.name} {c.child} \{{joinS ", " c.childAttrs}} SUBSET_OF {c.parent} \{{joinS ", " c.parentAttrs}};"
  let preds := cat.preds.reverse.map fun (name, pred) =>
    s!"CONSTRAINT {name} {printBool pred};"
  joinS "\n" (types ++ rels ++ views ++ indexes ++ inserts ++ incs ++ preds)

#guard
  match parseScript "RELATION S { sno INT, city TEXT } { KEY { sno } };" with
  | .ok [.rel "S" _ [["sno"]]] => true
  | _ => false

#guard
  match parseScript "S;" with
  | .ok [.query (.var "S")] => true
  | _ => false

end Algebra

end Web.Rel
