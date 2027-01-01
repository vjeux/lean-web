# Protocol

How the project's programs talk to each other: JSON, and the loop of a runner that answers line by line. `Protocol.Meta.Before` has the command `nothing_before_a_function`, which finds what a program makes again with each question. Specs [004](../../specs/004-testing-and-conformance/spec.md) (FR18) and [060](../../specs/060-sub-projects/spec.md) (FR3). It imports nothing, so that the runners of the sub-projects can use it too.

## Use it from Lean

`Protocol.Json` reads and prints JSON as our programs write it: one value on a line, with whole numbers only.

```lean
import Protocol.Json

open Protocol

def request : Except String Json := Json.read "{\"text\": \"café\", \"limits\": [10, 20]}"

#eval (request >>= Json.get "text" Json.str?).toOption
-- some "café"
#eval (request >>= Json.get "steps" Json.nat?)
-- Except.error "no `steps`"
#eval toString (Json.obj [("done", .bool true), ("sizes", .arr [.num 1, .num (-2)])])
-- "{\"done\":true,\"sizes\":[1,-2]}"
```

A text that is no JSON, or a field that is missing or of another kind, is an error that says what is wrong:

```lean
import Protocol.Json

open Protocol

#eval match Json.read "{\"a\": 1.5}" with
  | .ok value => toString value
  | .error why => why
-- "only integers are allowed"
```

A program that answers a request on each line of its input is `Protocol.serve` with one function:

```lean
import Protocol.Batch

open Protocol

/-- Answers `{"n": 20}` with `{"double": 40}`. -/
def answer (request : Json) : Except String (IO Json) := do
  let n ← request.get "n" Json.nat?
  return pure (.obj [("double", .num (2 * n))])

def main : IO UInt32 := serve answer
```
