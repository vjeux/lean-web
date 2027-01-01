import Pdf.Compare

/-!
# Objects that are compared (ISO 32000-2, annex J)

What takes long stands here and not in `Pdf.Compare`, for a program computes every value of a module that it imports when it starts.
-/

namespace Pdf.CompareTest

/-- spec 070 FR26, FR15: two rings of objects that lead to each other are equal when nothing on the way is different, whatever they are
numbered (J.4.2). -/
def rings_are_compared : Bool :=
  let ring (first count value : Nat) : List (Nat × Object) := (List.range count).map fun i =>
    (first + i, .dictionary [("Next", .reference (first + (i + 1) % count) 0), ("V", .integer (if i = 0 then value else 0))])
  let all := ring 1 1500 7 ++ ring 2001 1500 7 ++ ring 4001 1500 8 ++ ring 6001 1499 7
  let place : Place := { version := ⟨2, 0⟩, objects := Objects.of all }
  let same (a b : Nat) : Option Bool := (place.areEqual {} (.reference a 0) (.reference b 0)).toOption
  same 1 2001 == some true && same 1 4001 == some false && same 1 6001 == some false && same 1 2002 == some false
    && same 1 1 == some true

#guard rings_are_compared

end Pdf.CompareTest
