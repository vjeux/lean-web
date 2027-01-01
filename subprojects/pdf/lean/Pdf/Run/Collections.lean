import Pdf.Adobe.Collections
import Pdf.Run.Words

/-!
# The predefined CMaps for `pdf/collections` (spec 070 FR10, FR21)

`{"collections": {"map": "90ms-RKSJ-H", "codes": ["82a0", "41"]}}` asks for the characters of codes, each by its number in the collection, or null
for bytes that are no code, or more than one. `{"collections": {"ordering": "Japan1", "characters": [843]}}` asks what characters are in Unicode.
-/

namespace Pdf.Run.Coded

open Protocol (Json)

/-- The character of some bytes that are one code. -/
def characterOf (map : CMap) (code : List UInt8) : Json :=
  let (own, isKnown) := map.next code
  if isKnown && own == code then .num (map.character code true : Nat) else .null

def answer (request : Json) : Except String Json := do
  let list (name : String) : Except String (List Json) := match request.field? name with
    | some (.arr items) => .ok items
    | _ => .error s!"`{name}` is a list"
  match request.field? "map", request.field? "ordering" with
  | some (.str name), _ =>
    let some map := Adobe.predefined? name | return Protocol.unsupported s!"the CMap {name}"
    return .arr (← (← list "codes").mapM fun code => match code.hex? with
      | some bytes => .ok (characterOf map bytes.toList)
      | none => .error "`codes` has one that isn't bytes")
  | _, some (.str ordering) =>
    return .arr ((← list "characters").map fun one => orNull .str (one.nat?.bind (Adobe.textOfCollection? "Adobe" ordering)))
  | _, _ => throw "neither `map` nor `ordering`"

end Pdf.Run.Coded
