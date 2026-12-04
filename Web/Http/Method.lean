/-
HTTP methods the first apps use. The tokens are the case-sensitive RFC 9110 spellings.
-/

namespace Web.Http

/-- `GET`, `HEAD`, `POST`, `PUT`, and `DELETE`. Other method tokens are outside this layer. -/
inductive Method where
  | get
  | head
  | post
  | put
  | delete
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Method

/-- Wire spelling. -/
def toString : Method → String
  | .get => "GET"
  | .head => "HEAD"
  | .post => "POST"
  | .put => "PUT"
  | .delete => "DELETE"

instance : ToString Method where
  toString := toString

/-- Parse a method token. Matching is case-sensitive; anything else is `none`. -/
def ofString? : String → Option Method
  | "GET" => some .get
  | "HEAD" => some .head
  | "POST" => some .post
  | "PUT" => some .put
  | "DELETE" => some .delete
  | _ => none

theorem ofString?_toString (m : Method) : ofString? (toString m) = some m := by
  cases m <;> rfl

/-- A parsed method token is the canonical spelling. -/
theorem ofString?_eq (s : String) (m : Method) (h : ofString? s = some m) :
    s = toString m := by
  fun_cases ofString? s <;> simp [ofString?] at h <;> subst h <;> rfl

theorem toString_ascii (m : Method) : ∀ c ∈ (toString m).toList, c.toNat ≤ 127 := by
  cases m <;> decide

#guard toString .get = "GET"
#guard toString .head = "HEAD"
#guard toString .post = "POST"
#guard toString .put = "PUT"
#guard toString .delete = "DELETE"
#guard ofString? "PUT" = some .put
#guard ofString? "DELETE" = some .delete
#guard ofString? "get" = none
#guard ofString? "put" = none
#guard ofString? "Put" = none
#guard ofString? "delete" = none

end Method

end Web.Http
