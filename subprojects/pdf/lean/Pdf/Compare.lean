import Pdf.Filter.Decode
import Std.Data.HashSet

/-!
# When two objects are the same (ISO 32000-2, annex J)

Two objects can be written in different ways and still be one: this says whether they are, for what can be left out of a file because it is
there already.

Strings and names are the bytes that they stand for when they are read (J.3.3: 0x492117a3, 0x523bfe32, 0xe72b72f8, 0xfb8c3ab5, 0x428c595d,
0x90351d90; J.3.4, 0x9a16007d), and so are `true` and `false` (J.3.1, 0x651f8ec5), so here they only have to be compared.
-/

namespace Pdf

/-- What two dictionaries have to have in common to be equal: the values of each key, in any order, and without those that are null (J.3.6:
0xa6e7ee84, 0xa85b2fe4). Nothing where only one of them has a key. -/
def Place.valuesToCompare? (place : Place) (entries others : Dictionary) : Option (List (Object × Object)) :=
  let isThere (entry : String × Object) : Bool := place.follow entry.2 != .null
  let (entries, others) := (entries.filter isThere, others.filter isThere)
  if others.all fun (key, _) => (entries.lookup key).isSome then entries.mapM fun (key, value) => (others.lookup key).map (value, ·) else none

/-- Whether two objects are equal (J.2: 0x8d6a8579, 0xf1389133), with all that they lead to: arrays each with the one at its place (J.3.5,
0x5e95b2e6), and a number whether it was written with a point or not (J.3.2: 0x0d7461f9, 0xf3e14818, 0xf0264608). Two objects of the file
are compared once, so that nobody goes in a circle (J.4.2: 0xd92f4421, 0xba9b3a2d): what leads back to itself in both is equal when nothing
on the way is different. -/
def Place.areEqual (place : Place) (limits : Limits) (a b : Object) : Except Stop Bool :=
  go (limits.parts + place.objects.size) {} [(a, b)]
where
  go : (count : Nat) → (seen : Std.HashSet ((Nat × Nat) × (Nat × Nat))) → List (Object × Object) → Except Stop Bool
    | _, _, [] => .ok true
    | 0, _, _ => .error (.limit "objects that are compared")
    | count + 1, seen, (a, b) :: rest => do
      let pair? : Option ((Nat × Nat) × (Nat × Nat)) := do return (← place.identifier? a, ← place.identifier? b)
      if pair?.any fun pair => pair.1 = pair.2 || seen.contains pair then go count seen rest
      else
        let seen := pair?.elim seen seen.insert
        match place.follow a, place.follow b with
        | .array items, .array others => if items.length = others.length then go count seen (items.zip others ++ rest) else return false
        | .dictionary entries, .dictionary others => match place.valuesToCompare? entries others with
          | some own => go count seen (own ++ rest)
          | none => return false
        -- J.3.7: 0x95771878, 0x21d187ab
        | .stream entries data, .stream others other =>
          let plain (entries : Dictionary) : Dictionary := entries.filter fun (key, _) => !["Length", "Filter", "DecodeParms", "DL"].contains key
          let own? := match decoded place entries data limits, decoded place others other limits with
            | .ok data, .ok other => if data == other then place.valuesToCompare? (plain entries) (plain others) else none
            -- Where one can't be decoded, only the same bytes with the same filters are surely the same.
            | _, _ => if data == other then place.valuesToCompare? entries others else none
          match own? with
          | some own => go count seen (own ++ rest)
          | none => return false
        | a, b =>
          let isSame := match a.number?, b.number? with | some x, some y => decide (x = y) | _, _ => a == b
          if isSame then go count seen rest else return false

/-- spec 070 FR26: the two pictures of annex J: arrays that are not equal, and dictionaries that are. -/
def comparisons_of_figures : Bool :=
  let place : Place := { version := ⟨2, 0⟩ }
  let same (a b : Object) : Bool := (place.areEqual {} a b).toOption == some true
  !same (.array [.integer 1, .integer 2]) (.array [.integer 1, .integer 3]) && !same (.array [.integer 1]) (.array [.integer 1, .integer 2])
      && same (.integer 1) (.real 1)
    && same (.dictionary [("A", .integer 1), ("B", .name "x"), ("C", .null)]) (.dictionary [("B", .name "x"), ("A", .real 1)])
        && !same (.dictionary [("A", .integer 1)]) (.dictionary [("B", .integer 1)])

/-- spec 070 FR26, FR15: two rings of objects that lead to each other are equal when nothing on the way is different, whatever they are
numbered (J.4.2). -/
def rings_are_compared : Bool :=
  let ring (first count value : Nat) : List (Nat × Object) := (List.range count).map fun i =>
    (first + i, .dictionary [("Next", .reference (first + (i + 1) % count) 0), ("V", .integer (if i = 0 then value else 0))])
  let place : Place := { version := ⟨2, 0⟩, objects := Objects.of (ring 1 1500 7 ++ ring 2001 1500 7 ++ ring 4001 1500 8 ++ ring 6001 1499 7) }
  let same (a b : Nat) : Option Bool := (place.areEqual {} (.reference a 0) (.reference b 0)).toOption
  same 1 2001 == some true && same 1 4001 == some false && same 1 6001 == some false && same 1 2002 == some false && same 1 1 == some true

#guard rings_are_compared

#guard comparisons_of_figures

end Pdf
