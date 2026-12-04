import Todo.Impl
import Web.Http.Server

/-
The executable is the todo application on cleartext HTTP/1.1.
The address is `127.0.0.1`. The port is the first argument, or `8080`.
-/

def parsePort (args : List String) : IO UInt16 := do
  match args with
  | [] => pure 8080
  | [s] =>
    match s.toNat? with
    | some n =>
      if n < 65536 then
        pure (UInt16.ofNat n)
      else
        throw <| IO.userError s!"port out of range: {s}"
    | none =>
      throw <| IO.userError s!"not a port: {s}"
  | _ =>
    throw <| IO.userError "usage: web [port]"

def main (args : List String) : IO Unit := do
  let port ← parsePort args
  Web.Http.listen Todo.todo (Web.Http.loopback port)
