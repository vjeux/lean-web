import Pdf.Reach

/-!
# Objects that go from one file into another

The numbers of references mean something only in their own file. When something of a document goes into the data of a form, or back, whatever
it refers to goes with it, and each object gets a number that is free there (ISO 32000-2, 7.3.10 and 12.7.8.1).
-/

namespace Pdf

mutual

/-- An object with each of its references changed. -/
def Object.withReferences (change : Nat → Nat → Object) : Object → Object
  | .reference number generation => change number generation
  | .array items => .array (withReferencesOf change items)
  | .dictionary entries => .dictionary (withReferencesIn change entries)
  | .stream entries data => .stream (withReferencesIn change entries) data
  | object => object

def Object.withReferencesOf (change : Nat → Nat → Object) : List Object → List Object
  | [] => []
  | item :: rest => item.withReferences change :: withReferencesOf change rest

def Object.withReferencesIn (change : Nat → Nat → Object) : Dictionary → Dictionary
  | [] => []
  | (key, value) :: rest => (key, value.withReferences change) :: withReferencesIn change rest

end

/-- An object as it stands in another file where the numbers from `first` on are free, and the objects that come with it, each once. What leads to
nothing is null there, and so is what leads to a page or to the catalog, since such a file has none of this document. -/
def Place.copied (place : Place) (first : Nat) (object : Object) : Object × List (Nat × Object) :=
  let isLeftOut (object : Object) : Bool := match object, (object.entries.lookup "Type").map place.follow with
    | .null, _ => true
    | _, some (.name type) => ["Page", "Pages", "Template", "Catalog"].contains type
    | _, _ => false
  -- Nothing is looked for behind what is left out.
  let onward (_ : Unit) (entries : Dictionary) (_ : String) : Option Unit := if isLeftOut (.dictionary entries) then none else some ()
  let all := (place.visit onward [((), object)]).filterMap fun (_, one) => match one.reference? with
    | some key => let own := place.follow one; if isLeftOut own then none else some (key, own)
    | none => none
  let numbers : Std.TreeMap (Nat × Nat) Nat (compareLex (compareOn Prod.fst) (compareOn Prod.snd)) :=
    Std.TreeMap.ofList (all.mapIdx fun i (key, _) => (key, first + i)) _
  let renamed (object : Object) : Object := object.withReferences fun number generation => match numbers[(number, generation)]? with
    | some own => .reference own 0
    | none => .null
  (renamed object, all.mapIdx fun i (_, own) => (first + i, renamed own))

end Pdf
