/-
HTTP/1.1 request and response. The version is fixed, so it is not a field.
The body is the message body as bytes, after framing has been removed.
-/

import Web.Http.Method
import Web.Http.Status
import Web.Http.Headers
import Web.Http.Target

namespace Web.Http

/-- The only version this codec speaks. -/
def version : String := "HTTP/1.1"

instance : BEq Field where
  beq a b := a.name == b.name && a.value == b.value

/-- `request-line` fields plus a body. `target` is origin-form. -/
structure Request where
  method : Method
  target : Target
  headers : List Field
  body : ByteArray

/-- `status-line` fields plus a body. -/
structure Response where
  status : Status
  headers : List Field
  body : ByteArray

namespace Request

instance : BEq Request where
  beq a b :=
    a.method == b.method && a.target == b.target &&
      a.headers == b.headers && a.body == b.body

instance : Inhabited Request where
  default := { method := .get, target := .root, headers := [], body := default }

/-- `GET` with an empty body. -/
def get (target : Target) (headers : List Field := []) : Request where
  method := .get
  target := target
  headers := headers
  body := ByteArray.empty

/-- `POST` with the given body bytes. -/
def post (target : Target) (body : ByteArray) (headers : List Field := []) : Request where
  method := .post
  target := target
  headers := headers
  body := body

#guard (get Target.root).body == ByteArray.empty
#guard (get Target.root).method == .get
#guard (post Target.root ⟨#[1, 2, 3]⟩).body == ⟨#[1, 2, 3]⟩

end Request

namespace Response

instance : BEq Response where
  beq a b := a.status == b.status && a.headers == b.headers && a.body == b.body

instance : Inhabited Response where
  default := { status := .ok, headers := [], body := default }

/-- `200 OK` with the given body bytes. -/
def ok (body : ByteArray) (headers : List Field := []) : Response where
  status := .ok
  headers := headers
  body := body

#guard (ok ByteArray.empty).status == Status.ok
#guard (ok ⟨#[104, 105]⟩).body.size = 2

end Response

end Web.Http
