import Wasm.Text.Declarations

/-!
# All declarations of a text

They are read one behind the other, with how many things of each kind there are so far. No import can stand behind the first tag, global, memory, table or function, and there is at most one start (spec 016 FR2).
-/

namespace Wasm.Text

/-- What of the declarations so far matters for the order: whether there is a start, and the first of what no import may follow. -/
structure Order where
  start : Bool := false
  defined : Option String := none

/-- With one more, if it can stand there. -/
def Order.next (o : Order) (source : List Char) (e : Entry) : P Order :=
  let first (what : String) : P Order := pure { o with defined := o.defined.or (some what) }
  match e.decl with
  | .IMPORT .. => match o.defined with
    | some what => fail (.importAfter what) source
    | none => pure o
  | .START _ => if o.start then fail .starts source else pure { o with start := true }
  | .TAG _ => first "tag"
  | .GLOBAL .. => first "global"
  | .MEMORY _ => first "memory"
  | .TABLE .. => first "table"
  | .FUNC .. => first "function"
  | _ => pure o

/-- What all declarations add, the last one first in front of `acc`. -/
def allEntries (s : Scope) : (c : Counts) → (o : Order) → (acc : List Entry) → List Declaration → P (List Entry)
  | _, _, acc, [] => pure acc.reverse
  | c, o, acc, d :: ds => do
    let es ← entries s c d
    let o ← es.foldlM (fun o e => o.next d.source e) o
    allEntries s (es.foldl Counts.add c) o (es.reverseAux acc) ds

end Wasm.Text
