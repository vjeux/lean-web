import Fonts.Glyph
import Fonts.Variations.Test

/-!
# Small TrueType fonts, in the kernel

Whole font files of a few hundred bytes, and what their glyphs are: contours, what varies, and how the parts of a glyph are
placed, whose metrics they have, and which ones are refused.
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

/-- What a glyph of a font is, with values for its axes in whole units. -/
def outline (data : ByteArray) (values : List (String × Int)) (glyph : Nat) : Option (Outline Rat) := Except.toOption do
  let f ← Font.ofFile data
  f.outline (← f.instance (values.map fun (tag, value) => (.of tag, value * 0x10000))) glyph

/-- Three glyphs: none, a triangle with a side that bends, and the triangle beside itself at half its size. The font has
an axis from 0 to 100 that makes the triangle wider by 40. -/
def triangles : ByteArray :=
  let triangle : List UInt8 := words [1, 0, 0, 100, 200, 2, 0] ++ [0x31, 0x33, 0x26, 100, 50, 200]
  let pair := words [-1, 0, 0, 150, 200, 0x23, 1, 0, 0, 0x0B, 1, 100, 10, 0x2000]
  -- the points 0 and 1 have deltas, and 2 has to follow them
  let wider : List UInt8 := words [1, 10, 8, 0xA000 - 0x10000, 0x4000] ++ [2, 1, 0, 1, 1, 0, 40, 0x81]
  fontFile 0x00010000 [
    ("fvar", axes 1),
    ("glyf", triangle ++ pair),
    ("gvar", words [1, 0, 1, 0, 0, 28, 3, 0, 0, 28, 0, 0, 9, 9] ++ wider),
    ("head", headTable 1000 150),
    ("hhea", words [1, 0, 800, -200, 0, 500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3]),
    ("hmtx", words [500, 0, 120, 0, 170, 0]),
    ("loca", words [0, 0, 10, 24]),
    ("maxp", words [0, 0x5000, 3])]

/-- spec 064 FR2, FR24: contours with points on and off the curve, and a composite glyph with a component that is moved
and made smaller. -/
theorem triangles_outlines :
    outline triangles [] 0 = some {} ∧
    outline triangles [] 1 = some { points := #[⟨0, 0, .on⟩, ⟨100, 0, .on⟩, ⟨50, 200, .quadratic⟩], ends := #[2] } ∧
    outline triangles [] 2 = some {
      points := #[⟨0, 0, .on⟩, ⟨100, 0, .on⟩, ⟨50, 200, .quadratic⟩,
        ⟨100, 10, .on⟩, ⟨150, 10, .on⟩, ⟨125, 110, .quadratic⟩]
      ends := #[2, 5] } ∧
    outline triangles [] 3 = none := by
  decide +kernel

/-- spec 064 FR3, FR24: halfway along the axis the triangle is wider by half of 40, and the point without a delta goes
with the two that have one. A component is varied like the glyph it is. -/
theorem triangles_instance :
    outline triangles [("wght", 50)] 1 =
      some { points := #[⟨0, 0, .on⟩, ⟨120, 0, .on⟩, ⟨60, 200, .quadratic⟩], ends := #[2] } ∧
    outline triangles [("wght", 1000)] 2 = some {
      points := #[⟨0, 0, .on⟩, ⟨140, 0, .on⟩, ⟨70, 200, .quadratic⟩,
        ⟨100, 10, .on⟩, ⟨170, 10, .on⟩, ⟨135, 110, .quadratic⟩]
      ends := #[2, 5] } := by
  decide +kernel

/-! ## The deltas of points -/

/-- spec 064 FR3: the standard's example of two regions ("Interpolation Example"): where one axis is at 0.2 and the other one at
0.7, the deltas of the one region count 0.2 and those of the other 0.7. Coordinates count in tenths here. -/
theorem deltas_of_the_standard :
    let variation (peak xs ys : List Int) : TupleVariation := {
      peak := tuple peak, data := window (0x45 :: words xs ++ 0x45 :: words ys)
      shared := some none }
    let weight := variation [10, 0] [234, -26, -26, 234, 0, 209] [-135, -135, 175, 175, 0, 0]
    let width := variation [0, 10] [165, 20, 20, 165, 0, 187] [-2, -2, 2, 2, 0, 0]
    (glyphDeltas #[weight, width] #[2, 7] #[3] (.replicate 6 0) (.replicate 6 0) 100).toOption.map (·.1) =
      some #[(1623 / 10, -284 / 10), (88 / 10, -284 / 10), (88 / 10, 364 / 10), (1623 / 10, 364 / 10), (0, 0), (1727 / 10, 0)] := by
  decide +kernel

/-- spec 064 FR3: the deltas for y follow those for x in one sequence, so a run can have some of both. -/
theorem runs_of_x_and_y :
    let deltas (bytes : List UInt8) :=
      let v : TupleVariation := { peak := tuple [10], data := window bytes, shared := some none }
      (glyphDeltas #[v] #[10] #[0] (.replicate 2 0) (.replicate 2 0) 100).toOption.map (·.1)
    deltas [1, 40, 30, 1, 0xF8, 5] = some #[(40, -8), (30, 5)] ∧ deltas [3, 40, 30, 0xF8, 5] = some #[(40, -8), (30, 5)] ∧
    deltas [0, 40, 1, 30, 0xF8, 0, 5] = some #[(40, -8), (30, 5)] := by
  decide +kernel

/-- spec 064 FR3: a point without a delta, in the standard's example between the two that have one in x, and beyond the second one
in y; it is the same the other way round. Where both are at one place it has their delta if they have the same, and otherwise
none. -/
theorem inferred_deltas :
    inferredDelta (245, 28) (305, -42) 260 = 21 / 2 ∧ inferredDelta (305, -42) (245, 28) 260 = 21 / 2 ∧
    inferredDelta (10, -62) (20, -57) 30 = -57 ∧ inferredDelta (20, -57) (10, -62) 5 = -62 ∧
    inferredDelta (10, 7) (10, 7) 30 = 7 ∧ inferredDelta (10, 7) (10, 8) 30 = 0 := by
  decide +kernel

/-- spec 064 FR3: the same in FreeType and skrifa, where the way between the two points is -10/60 as steep as the distance and that is -10923/65536. -/
theorem inferred_deltas_of_engines :
    inferredDelta16 (245, 28) (305, -42) 260 = 688123 / 65536 ∧ inferredDelta16 (305, -42) (245, 28) 260 = 688123 / 65536 ∧
    inferredDelta16 (10, -62) (20, -57) 30 = -57 ∧ inferredDelta16 (20, -57) (10, -62) 5 = -62 ∧
    inferredDelta16 (10, 7) (10, 7) 30 = 7 ∧ inferredDelta16 (10, 7) (10, 8) 30 = 0 := by
  decide +kernel

/-- spec 064 FR3: which points a point without a delta follows: the nearest ones before and after it in its own contour, also around
its end. One point with a delta moves its whole contour, and none leaves it where it is. -/
theorem inferred_deltas_of_contours :
    -- three contours of 4, 3 and 2 points
    inferDeltas #[3, 6, 8] #[0, 10, 20, 30, 0, 10, 20, 0, 10] #[some 8, none, some 4, none, none, some 5, none, none, none] =
      #[8, 6, 4, 4, 5, 5, 5, 0, 0] ∧
    inferDeltas #[3] #[10, 0, 20, 30] #[none, some 4, none, some 1] = #[3, 4, 2, 1] ∧
    -- a point that is in no contour, as the phantom points are, has only the delta that it is given
    inferDeltas #[1] #[0, 5, 9, 9] #[some 3, none, none, some 2] = #[3, 3, 0, 2] := by
  decide +kernel

/-! ## Descriptions of glyphs -/

/-- spec 064 FR2: a flag that stands for several points, coordinates of no byte, of one with its sign in the flag, and of two; and
descriptions that do not fit together. -/
theorem descriptions_of_glyphs :
    let read (numbers : List Int) (bytes : List UInt8) := do
      let some g ← TrueType.readGlyph (window (words numbers ++ bytes)) | throw "no glyph"
      let .simple g := g.shape | throw "no simple glyph"
      return (g.points.toList.map fun p => (p.x, p.y, p.onCurve), g.endPtsOfContours.toList)
    let header : List Int := [1, 0, 0, 100, 100]
    -- four points: the first two have one flag, both coordinates of one byte, the first positive and the second negative
    (read (header ++ [3, 0]) ([0x1F, 1, 0x30, 0x01] ++ [10, 20] ++ words [300] ++ [1, 2] ++ words [-7])).toOption =
      some ([(10, -1, true), (30, -3, true), (30, -3, false), (330, -10, true)], [3]) ∧
    fault (read [2, 0, 0, 9, 9, 3, 1, 0] [1, 1, 1, 1]) = some (.broken "a contour ends before it begins") ∧
    fault (read (header ++ [0, 0]) [0x39, 1]) = some (.broken "flags for more points than there are") ∧
    fault (read (header ++ [0, 0]) [0x01, 0, 0, 0]) = some (.broken "a read beyond the end") ∧
    -- without contours nothing has to follow the header, and without bytes there is no glyph
    (read [0, 0, 0, 0, 0] []).toOption = some ([], []) ∧ (TrueType.readGlyph .empty).toOption.map (·.isNone) = some true := by
  decide +kernel

/-- The outlines of that font at its default. -/
def trianglesSource : Source :=
  let read : Read Source := do
    let .trueType s ← (← Font.ofFile triangles).outlines #[0] | throw "no TrueType outlines"
    return s
  read.toOption.getD default

/-- spec 064 FR3: `glyph_default` refuses a reader that takes the instance one step beside the one it is asked for (spec 005
FR13). -/
theorem moved_glyph_is_wrong :
    ¬ Source.IsPlainAtDefault fun s => ({ s with instance_ := s.instance_.map (· + 1) } : Source).glyph := by
  intro h
  have h := congrArg (fun read => (read [] 1 10).toOption.map fun g => g.1.outline.points.toList.map (·.x))
    (h trianglesSource (by decide +kernel) 1)
  revert h
  decide +kernel

/-! ## Composite glyphs -/

/-- A font `glyf` with these glyphs, all of them with an advance of 100 and their left edge at 0, and other tables, which count in
place of its own when they have the same tag. -/
def font (glyphs : List (List UInt8)) (others : List (String × List UInt8) := []) (version : Nat := 0x00010000) : ByteArray :=
  let ends := glyphs.foldl (init := [0]) fun ends g => ends ++ [ends.getLast! + g.length / 2]
  let count := glyphs.length
  let tables := others ++ [
    ("glyf", glyphs.flatten),
    ("head", headTable 1000 100),
    ("hhea", words [1, 0, 800, -200, 0, 100, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, count]),
    ("hmtx", words ((List.range count).flatMap fun (k : Nat) => [(100 + k : Int), 0])),
    ("loca", words (ends.map Int.ofNat)),
    ("maxp", words [0, 0x5000, count])]
  fontFile version tables

/-- A triangle: (0, 0), (10, 0), (0, 20). -/
def triangle : List UInt8 := words [1, 0, 0, 10, 20, 2, 0] ++ [0x31, 0x33, 0x27, 10, 10, 20]

/-- A composite glyph of these components, each its flags, its glyph and the numbers after them. All but the last have
MORE_COMPONENTS, and all have words for arguments. -/
def composite (components : List (Nat × Nat × List Int)) : List UInt8 :=
  words [-1, 0, 0, 10, 20] ++ (components.zipIdx.flatMap fun ((flags, glyph, numbers), k) =>
    words ((((flags + 1 + if k + 1 < components.length then 0x20 else 0 : Nat) : Int)) :: (glyph : Int) :: numbers))

/-- The flags of components (`glyf`, "Component Glyph flags"). -/
def offsets := 0x0002
def oneScale := 0x0008
def twoScales := 0x0040
def fourScales := 0x0080
/-- What a glyph of a font is. -/
def get (data : ByteArray) (glyph : Nat) (instance_ : Coordinates := #[]) (options : OutlineOptions := {}) :
    Read (Outline Rat) := do
  (← Font.ofFile data).outline instance_ glyph options

def points (r : Read (Outline Rat)) : Option (List (Rat × Rat)) :=
  r.toOption.map fun o => o.points.toList.map fun p => (p.x, p.y)

/-- The glyph after the triangle, which has these components. -/
def made (components : List (Nat × Nat × List Int)) (glyph : Nat := 1) (options : OutlineOptions := {}) : Read (Outline Rat) :=
  get (font [triangle, composite components]) glyph #[] options

/-- Vertical metrics for two glyphs: an advance of 300, and 7 from the top to where the glyph begins. -/
def vertical : List (String × List UInt8) := [("vhea", metricsHeader 2), ("vmtx", words [300, 7, 300, 7])]

/-! ## Tables that need each other -/

/-- Tables without any variations, for so many axes and glyphs. -/
def gvar (axisCount glyphCount : Int) : String × List UInt8 := ("gvar", words ([1, 0, axisCount, 0, 0, 22 + 2 * glyphCount,
  glyphCount, 0, 0, 22 + 2 * glyphCount] ++ List.replicate (glyphCount.toNat + 1) 0))
end Fonts.TrueType.Test
