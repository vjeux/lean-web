import Codecs.Gen.Av1.Index
import Codecs.Gen.H264.Index
import Codecs.Gen.Vp9.Index
import Codecs.Notation.Order
import Codecs.Notation.Signs
import Protocol.Batch

/-!
# What the library has of a text

The answers to the suite `codecs/notation`: the signs of a function, a table or a constant, and the names of all.
-/

namespace Codecs.Run

open Protocol Codecs.Notation

/-- What the library has of a text. -/
structure Text where
  functions : List Function
  tables : List Table
  constants : List Constant

def texts : List (String × Text) :=
  [("av1", { functions := Av1.functions, tables := Av1.tables, constants := Av1.constants }),
    ("vp9", { functions := Vp9.functions, tables := Vp9.tables, constants := Vp9.constants }),
    ("h264", { functions := H264.functions, tables := H264.tables, constants := H264.constants })]

/-- What a text writes, with its section, and whether its signs belong to this tree: to each row of signs there is one tree by the order of operations, and signs alone do not say that it is this one. -/
def written (own : Option (String × List String × Bool)) : Json := match own with
  | some («section», signs, isOrdered) => .obj [("section", .str «section»), ("signs", .arr (signs.map .str)), ("isOrdered", .bool isOrdered)]
  | none => unsupported "nothing with this name"

/-- The answer to `{"text": "av1", "function": …}`, or with `table`, `constant` or `names`. -/
def ofText (name : String) (request : Json) : Except String Json := do
  let some text := texts.lookup name | throw s!"no text is called {name}"
  if let some (.str name) := request.field? "function" then
    return written ((text.functions.find? (·.name == name)).map fun own => (own.section, own.signs, Stmt.areOrdered own.body))
  if let some (.str name) := request.field? "table" then
    return written ((text.tables.find? (·.name == name)).map fun own => (own.section, own.signs, own.isOrdered))
  if let some (.str name) := request.field? "constant" then
    return written ((text.constants.find? (·.name == name)).map fun own => (own.section, own.value.signs [], own.value.isOrdered))
  if (request.field? "names").isSome then
    let names := text.functions.map (·.name) ++ text.tables.map (·.name) ++ text.constants.map (·.name)
    return .arr ((names.toArray.qsort (· < ·)).toList.map .str)
  throw "nothing that is asked"

end Codecs.Run
