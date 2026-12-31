import Crypto.Asn1.Write
import Crypto.Pkix.Modules
import Crypto.Run.Asn1

/-!
# The modules of the library, for the suite `crypto/modules`

What the library has read of a module, so that somebody who reads the text by another program can compare them, and what is wrong with it beside all the others; and whether what a text prints of
ASN.1 beside what it says is what a module has.
-/

namespace Crypto.Run.Notation

open Crypto.Asn1 Crypto.Pkix
open Protocol (Json)
open Request

/-- All modules together. One that two texts print, item for item the same, is there once. -/
def together : Thunk Spec := .mk fun _ =>
  let distinct := modules.get.foldl (init := ([] : List Module)) fun before (_, own) => if before.any (·.items == own.items) then before else own :: before
  Spec.of distinct.reverse (areObjectsAlike := true)

/-- A module by its text and its name: its items as they come out of what was read of it. -/
def module (r : Json) : Answer := do
  let (text, name) := (← string r "text", ← string r "name")
  let some (_, own) := modules.get.find? fun (of, own) => of == text && own.name == name | return failed "the library has no such module"
  return .obj [("items", .arr (own.items.map fun one => .str one.written))]

/-- What is wrong with a module beside all the others. -/
def moduleCheck (r : Json) : Answer := do
  let name ← string r "name"
  if !together.get.modules.any (·.name == name) then return failed "the library has no such module"
  return .obj [("wrong", .arr ((together.get.wrongIn [name]).eraseDups.map fault))]

/-- Whether a module has an assignment as it is in `by_`: with the same items, or for an object identifier with the same numbers, however these are written. -/
def isInAModule (spec : Spec) (by_ : Module) (one : Assignment) : Bool :=
  spec.modules.any fun module => module.name != by_.name && (module.assigned? one.name).any fun other =>
    itemsOf other.written == itemsOf one.written || match one.meaning, other.meaning with
      | .value _ a, .value _ b => (spec.arcsAt spec.fuel by_ a).any fun arcs => spec.arcsAt spec.fuel module b == some arcs
      | _, _ => false

/-- What a text prints of ASN.1 beside what it says, by the names of the assignments: those that a module has too (`same`), those that a module has otherwise (`other`), those that none has (`new`), and
the object identifiers that no module has and that lead to no numbers (`unnumbered`). A name that stands for something in another section of the text is one here. -/
def piece (r : Json) : Answer := do
  let (text, written) := (← string r "text", ← string r "written")
  match readPiece text written with
  | .error why => return failed why
  | .ok own =>
    let whole := { (ofPieces text).getD own with name := "Pieces" }
    let spec := Spec.of (together.get.modules ++ [whole]) (areObjectsAlike := true)
    let has (one : Assignment) : Bool := spec.modules.any fun module => module.name != whole.name && (module.assigned? one.name).isSome
    let names (all : List Assignment) : Json := .arr (all.map fun one => .str one.name)
    let (same, others) := own.assignments.partition (isInAModule spec whole)
    let (other, new) := others.partition has
    let isUnnumbered (one : Assignment) : Bool := match one.meaning with
      | .value .objectIdentifier value => (spec.arcsAt spec.fuel whole value).isNone
      | _ => false
    return .obj [("same", names same), ("other", names other), ("new", names new), ("unnumbered", names (others.filter isUnnumbered))]

/-- What can be asked of the library's modules. -/
def ofModules : List (String × (Json → Answer)) := [("asn1 module", module), ("asn1 module check", moduleCheck), ("asn1 piece", piece)]

end Crypto.Run.Notation
