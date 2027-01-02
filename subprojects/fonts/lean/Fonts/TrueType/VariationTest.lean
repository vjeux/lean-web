import Fonts.TrueType.Test

/-!
# Composite glyphs and points that vary
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

/-- spec 064 FR3: the phantom points of a composite glyph vary too, the first two across only: their y does not count
(`gvar#point-numbers-and-processing-for-composite-glyphs`). A component that is placed by such a point goes with it. -/
def phantom_points_of_composites : Bool := decide <|
    -- deltas of 40 across and 7 up for the point 3 of the glyph 1: two components, and where the next glyph starts
    let deltas : List UInt8 := words [1, 10, 7, 0xA000 - 0x10000, 0x4000] ++ [1, 0, 3, 0, 40, 0, 7, 0]
    let data := font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [4, 1])]] [
      ("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 26, 2, 0, 0, 26, 0, 0, 9] ++ deltas)]
    points (get data 1) = some [(0, 0), (10, 0), (0, 20), (91, 0), (101, 0), (91, 20)] ∧
    points (get data 1 #[0x2000]) = some [(0, 0), (10, 0), (0, 20), (111, 0), (121, 0), (111, 20)] ∧
    points (get data 1 #[0x4000]) = some [(0, 0), (10, 0), (0, 20), (131, 0), (141, 0), (131, 20)]

#guard phantom_points_of_composites

/-- spec 064 FR3: the vertical phantom points of a composite glyph vary up and down only
(`gvar#point-numbers-and-processing-for-composite-glyphs`). -/
def vertical_phantom_points_of_composites : Bool := decide <|
    let deltas : List UInt8 := words [1, 10, 7, 0xA000 - 0x10000, 0x4000] ++ [1, 0, 4, 0, 40, 0, 7, 0]
    let data := font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [5, 0])]] ([
      ("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 26, 2, 0, 0, 26, 0, 0, 9] ++ deltas)] ++ vertical)
    (points (get data 1)).map (·.drop 3) = some [(0, 27), (10, 27), (0, 47)] ∧
    (points (get data 1 #[0x4000])).map (·.drop 3) = some [(0, 34), (10, 34), (0, 54)]

#guard vertical_phantom_points_of_composites

/-- spec 064 FR3: a component that an instance moves by 20½ across and 3¾ up is there, and for FreeType and skrifa at the nearest whole units, a half upwards (`Fonts.Rounding`). -/
def places_of_components : Bool := decide <|
    -- the point 0 of the glyph 1 is the place of its one component
    let deltas : List UInt8 := words [1, 10, 9, 0xA000 - 0x10000, 0x4000] ++ [1, 0, 0, 0x40, 0, 41, 0x40, 0, 7, 0]
    let data := font [triangle, composite [(offsets, 0, [3, 0])]] [
      ("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 26, 2, 0, 0, 26, 0, 0, 10] ++ deltas)]
    let at_ (rounding : Rounding) := points (get data 1 #[0x2000] { rounding })
    at_ .exact = some [(23 + 1 / 2, 3 + 1 / 2), (33 + 1 / 2, 3 + 1 / 2), (23 + 1 / 2, 23 + 1 / 2)] ∧
    at_ .freeType = some [(24, 4), (34, 4), (24, 24)] ∧ at_ .skrifa = at_ .freeType ∧
    points (get data 1 #[0x1000] { rounding := .skrifa }) = some [(13, 2), (23, 2), (13, 22)]

#guard places_of_components

/-- spec 064 FR3: an offset that is scaled by a half and moves by 20½ across and 3½ up: FreeType has it in whole units with that and scales it then, and skrifa scales it before. -/
def scaled_places_of_components : Bool := decide <|
    let deltas : List UInt8 := words [1, 10, 9, 0xA000 - 0x10000, 0x4000] ++ [1, 0, 0, 0x40, 0, 41, 0x40, 0, 7, 0]
    let data := font [triangle, composite [(offsets + oneScale + 0x0800, 0, [3, 0, 0x2000])]] [
      ("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 26, 2, 0, 0, 26, 0, 0, 10] ++ deltas)]
    let at_ (rounding : Rounding) := (points (get data 1 #[0x2000] { rounding })).bind (·.head?)
    at_ .exact = some (47 / 4, 7 / 4) ∧ at_ .freeType = some (12, 2) ∧ at_ .skrifa = some (23, 4)

#guard scaled_places_of_components

/-- spec 064 FR3: where a glyph starts in an instance, which is where its outline is measured from, and where the next one does. FreeType leaves the start where the default has it when the font has `HVAR`, and
the end is as far from it as the advance with the delta of that table, here 9½ for the glyph 3; and not so without it. -/
theorem sides_of_instances :
    let more (has : Bool) : Option (Nat → Read Rat) := if has then some fun glyph => .ok (glyph * 3 + 1 / 2) else none
    let sides (rounding : Rounding) (has : Bool × Bool) (isSimple : Bool) :=
      ({ (default : Source) with rounding, more? := (more has.1, more has.2) } : Source).sides 3 isSimple #[(1, 0), (2, 0), (0, 5), (0, 4)] #[(5 / 4, 0), (7 / 2, 0), (0, 13 / 4), (0, -9 / 2)]
        |>.toOption.map Array.toList
    let moved : List (Rat × Rat) := [(5 / 4, 0), (7 / 2, 0), (0, 13 / 4), (0, -9 / 2)]
    let rounded : List (Rat × Rat) := [(1, 0), (4, 0), (0, 3), (0, -4)]
    (∀ isSimple, sides .exact (true, true) isSimple = some moved) ∧
    sides .skrifa (true, false) true = some rounded ∧ sides .skrifa (false, true) true = some moved ∧ sides .skrifa (false, false) false = some rounded ∧
    sides .freeType (false, false) false = some rounded ∧ sides .freeType (false, false) true = some moved ∧
    (∀ isSimple, sides .freeType (true, true) isSimple = some [(1, 0), (12, 0), (0, 5), (0, -6)]) ∧
    sides .freeType (true, false) false = some [(1, 0), (12, 0), (0, 3), (0, -4)] ∧ sides .freeType (false, true) false = some [(1, 0), (4, 0), (0, 5), (0, -6)] := by
  decide +kernel

/-- spec 064 FR3: a glyph that starts 2½ further on in an instance: a triangle, a glyph of it, one without points, and a glyph that has the metrics of the last one. FreeType and skrifa round that for all but the
triangle, whose advance and that of a glyph with its metrics are measured before. -/
def starts_of_instances : Bool :=
  let deltas (point : UInt8) : List UInt8 := words [1, 10, 6, 0xA000 - 0x10000, 0x4000] ++ [1, 0, point, 0, 5, 0x80]
  let data := font [triangle, composite [(offsets, 0, [0, 0])], [], composite [(offsets, 0, [0, 0]), (offsets + 0x0200, 2, [0, 0])]] [
    ("fvar", axes 1),
    ("gvar", words [1, 0, 1, 0, 0, 30, 4, 0, 0, 30, 0, 8, 16, 24, 24] ++ deltas 3 ++ deltas 1 ++ deltas 0)]
  let at_ (rounding : Rounding) := [0, 1, 3].map fun glyph => (points (get data glyph #[0x2000] { rounding })).bind (·.head?)
  let moved (glyph : Nat) := (do
    let .trueType s ← (← Font.ofFile data).outlines #[0x2000] (rounding := .freeType) | throw "no TrueType outlines"
    return ((← s.glyph 100 [] glyph 1000).1.moved.map (·.1)).toList : Read (List Rat)).toOption
  at_ .exact = [some (-5 / 2, 0), some (-5 / 2, 0), some (-5 / 2, 0)] && at_ .freeType = [some (-5 / 2, 0), some (-3, 0), some (-3, 0)] && at_ .skrifa = at_ .freeType &&
  moved 0 = some [5 / 2, 100, 0, 0] && moved 1 = some [5 / 2, 101, 0, 0] && moved 3 = some [5 / 2, 102, 0, 0]

#guard starts_of_instances

/-- spec 064 FR3: what a point without a delta gets across goes by where the points are across, and up by where they are up: a quarter of 30 here, and not the half. -/
theorem inferred_deltas_of_both_axes :
    let v : TupleVariation := { peak := tuple [10], data := window [2, 1, 0, 2, 3, 0, 8, 0, 30], shared := none }
    let all (rounding : Rounding) := (glyphDeltas #[v] #[10] #[2] #[0, 10, 20] #[0, 5, 20] 100 (rounding := rounding)).toOption.map (·.1)
    all .exact = some #[(0, 0), (4, 15 / 2), (8, 30)] ∧ all .freeType = some #[(0, 0), (65535 / 16384, 15 / 2), (8, 30)] := by
  decide +kernel

/-- spec 064 FR3: deltas that have no points of their own, when there are none that several share, are for all points. -/
def deltas_without_points : Bool := decide <|
    let data (index : Int) (deltas : List UInt8) : List (String × List UInt8) := [("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 24, 1, 0, 0, 24, 0, 11] ++ words [1, 10, 12, index, 0x4000] ++ deltas)]
    let get (index : Int) (deltas : List UInt8) := points (get (font [triangle] (data index deltas)) 0 #[0x4000])
    -- 5 across for each of the three points
    get (0x8000 - 0x10000) [2, 5, 5, 5, 0x83, 0x86, 0, 0, 0, 0, 0, 0] = some [(5, 0), (15, 0), (5, 20)] ∧
    -- the same with a list of its own, for the point 1
    get (0xA000 - 0x10000) [1, 0, 1, 0, 5, 0x80, 0, 0, 0, 0, 0, 0] = some [(5, 0), (15, 0), (5, 20)]

#guard deltas_without_points

/-- spec 064 FR3: the same in a font. The point 1 is as high as the point 0 and goes up with it, though the other two are in one place across and have other deltas. -/
def inferred_deltas_of_a_font : Bool := decide <|
    let deltas : List UInt8 := words [1, 10, 8, 0xA000 - 0x10000, 0x4000] ++ [2, 1, 0, 2, 0x81, 1, 5, 9]
    points (get (font [triangle] [("fvar", axes 1), ("gvar", words [1, 0, 1, 0, 0, 24, 1, 0, 0, 24, 0, 9] ++ deltas)]) 0 #[0x4000]) = some [(0, 5), (10, 5), (0, 29)]

#guard inferred_deltas_of_a_font

/-- spec 064 FR3: a point that is named twice gets both of its deltas (`otvarcommonformats#packed-point-numbers/36`). -/
theorem points_that_are_named_twice :
    let v : TupleVariation := { peak := tuple [10], data := window [2, 1, 1, 0, 3, 3, 4, 5, 6], shared := none }
    (glyphDeltas #[v] #[10] #[] (.replicate 3 0) (.replicate 3 0) 100).toOption.map (·.1) = some #[(0, 0), (7, 11), (0, 0)] := by
  decide +kernel

end Fonts.TrueType.Test
