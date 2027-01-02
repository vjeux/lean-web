import Fonts.FileTest
import Fonts.Glyph

/-!
# Small CFF fonts, in the kernel

One font or more for each choice that the CFF formats leave to a reader, and for each thing that is refused.
-/

namespace Fonts.Cff.Test

open Fonts.FileTest

/-- What a glyph of a font is, with values for its axes in whole units. -/
def outline (data : ByteArray) (values : List (String × Int)) (glyph : Nat) : Option (Outline Rat) := Except.toOption do
  let f ← Font.ofFile data
  f.outline (← f.instance (values.map fun (tag, value) => (.of tag, value * 0x10000))) glyph

/-- An INDEX (Adobe #5176 §5) of objects that take less than 255 bytes, whose offsets have one byte or two. -/
def index (objects : List (List UInt8)) (isWide : Bool := false) : List UInt8 :=
  let ends := objects.foldl (init := [1]) fun ends o => ends ++ [ends.getLast! + o.length]
  words [objects.length] ++ if objects.isEmpty then [] else if isWide then 2 :: words (ends.map Int.ofNat) ++ objects.flatten else 1 :: ends.map UInt8.ofNat ++ objects.flatten

/-- A number of a charstring or a DICT from -107 to 107. -/
def n (k : Int) : UInt8 := .ofNat (k + 139).toNat

/-- A font of two charstrings: `endchar`, and `10 20 rmoveto 100 hlineto 0 50 -50 50 0 100 rrcurveto endchar`. -/
def charstrings : ByteArray :=
  fontFile (Tag.of "OTTO").code [
    ("CFF ", [1, 0, 4, 1] ++ index [[0x41]] ++ index [[28, 0, 23, 17]] ++ index [] ++ index [] ++
      index [[14], [n 10, n 20, 21, n 100, 6, n 0, n 50, n (-50), n 50, n 0, n 100, 8, 14]]),
    ("head", headTable 1000 110),
    ("maxp", words [0, 0x5000, 2])]

/-- spec 064 FR2, FR24: a line and a cubic curve, relative to the point before each. -/
theorem charstrings_outlines :
    outline charstrings [] 0 = some {} ∧
    outline charstrings [] 1 = some {
      points := #[⟨10, 20, .on⟩, ⟨110, 20, .on⟩, ⟨110, 70, .cubic⟩, ⟨60, 120, .cubic⟩, ⟨60, 220, .on⟩]
      ends := #[4] } := by
  decide +kernel

/-- `.001` and `.0005` as real numbers of a DICT (§4). -/
def thousandth : List UInt8 := [30, 0xA0, 0x01, 0xFF]
/-- A matrix that leaves an em an em, one with a slant and an offset, one of 2000 units for an em, and the usual one of 1000. -/
def one : List UInt8 := [n 1, n 0, n 0, n 1, n 0, n 0]
/-- Where the line of each of the three glyphs ends. -/
def ends (data : ByteArray) : List (Option (Rat × Rat)) :=
  (List.range 3).map fun g => (outline data [] g).bind (·.points.back?.map fun p => (p.x, p.y))

/-! ## Fonts with a Private DICT, and `CFF2` -/

/-- A number of 16 bits, in a DICT or a charstring. -/
def number (k : Int) : List UInt8 := 28 :: words [k]

/-- A font `CFF ` whose Top DICT and Private DICT begin with these bytes, and whose `maxp` says so many glyphs. `charset?` has the
SIDs of the glyphs after the first one, `others` are more tables, and `afterPrivate` is what follows the Private DICT. -/
def cff (charStrings : List (List UInt8)) (top privateDict : List UInt8 := []) (glyphCount : Nat := charStrings.length)
    (charset? : Option (List Int) := none) (others : List (String × List UInt8) := []) (afterPrivate : List UInt8 := []) : ByteArray :=
  let dict (at_ privateAt charsetAt : Nat) :=
    top ++ (if charset?.isSome then number charsetAt ++ [15] else []) ++ number at_ ++ [17] ++
      number privateDict.length ++ number privateAt ++ [18]
  let before (d : List UInt8) := [1, 0, 4, 1] ++ index [[0x41]] ++ index [d] ++ index [] ++ index []
  let start := (before (dict 0 0 0)).length
  let glyphs := index charStrings
  let private_ := start + glyphs.length
  fontFile (Tag.of "OTTO").code ([
    ("CFF ", before (dict start private_ (private_ + privateDict.length + afterPrivate.length)) ++ glyphs ++ privateDict ++
      afterPrivate ++ (charset?.map fun sids => 0 :: words sids).getD []),
    ("head", headTable 1000 200),
    ("maxp", words [0, 0x5000, glyphCount])] ++ others)

/-- A font `CFF2` with an axis, and with one region on it that has this peak and end, unless `regions` has others, each with a start, a
peak and an end for each axis. `length?` is what the store says of its own length, `axisCount` how many axes `fvar` has, `others` are more
tables, and `fontDict` and `topDict` are what the FontDICT and the TopDICT begin with. With `isWide` the offsets of the charstrings have two bytes, and `afterPrivate` is
what follows the Private DICT. -/
def cff2 (charStrings : List (List UInt8)) (peak : Int := 0x4000) (regions : List (List Int) := [[0, peak, peak]])
    (length? : Option Nat := none) (axisCount : Nat := 1) (others : List (String × List UInt8) := [])
    (privateDict fontDict topDict : List UInt8 := []) (isWide : Bool := false) (afterPrivate : List UInt8 := []) : ByteArray :=
  let index2 (objects : List (List UInt8)) (isWide : Bool := false) : List UInt8 := words [0] ++ index objects isWide
  let count : Int := regions.length
  let axesOfRegions : Int := ((regions.headD [0, 0, 0]).length / 3 : Nat)
  let length : Int := (length?.map fun n => (n : Int)).getD (22 + 6 * axesOfRegions * count + 2 * count)
  let store := words [length, 1, 0, 12, 1, 0, 16 + 6 * axesOfRegions * count] ++ words ([axesOfRegions, count] ++ regions.flatten) ++
    words ([0, 0, count] ++ (List.range regions.length).map fun (k : Nat) => (k : Int))
  let dict (glyphs fonts regions : Nat) := topDict ++ number glyphs ++ [17] ++ number fonts ++ [12, 36] ++ number regions ++ [24]
  let before (d : List UInt8) := [2, 0, 5] ++ words [d.length] ++ d ++ index2 []
  let start := (before (dict 0 0 0)).length
  let glyphs := index2 charStrings isWide
  let fonts (at_ : Nat) := index2 [fontDict ++ number privateDict.length ++ number at_ ++ [18]]
  let regions := start + glyphs.length + (fonts 0).length
  fontFile (Tag.of "OTTO").code ([
    ("CFF2", before (dict start (start + glyphs.length) regions) ++ glyphs ++ fonts (regions + store.length) ++ store ++ privateDict ++ afterPrivate),
    ("fvar", axes axisCount),
    ("head", headTable 1000 200),
    ("maxp", words [0, 0x5000, charStrings.length])] ++ others)

/-- A glyph of a font at normalized coordinates. -/
def glyphAt (data : ByteArray) (instance_ : Coordinates) (glyph : Nat) (options : OutlineOptions := {}) : Read (Outline Rat) := do
  (← Font.ofFile data).outline instance_ glyph options

/-- The points of a glyph, if there is one. -/
def points (data : ByteArray) (instance_ : Coordinates := #[]) (options : OutlineOptions := {}) : Option (List (Rat × Rat)) :=
  (glyphAt data instance_ 1 options).toOption.map fun o => o.points.toList.map fun p => (p.x, p.y)

/-- A triangle: `0 hmoveto 9 9 -9 hlineto endchar`. -/
def triangle : List UInt8 := [n 0, 22, n 9, n 9, n (-9), 6, 14]

/-! ## Variations -/

/-- `10 20 rmoveto 100 40 1 blend hlineto 50 vlineto`: the line is longer by 40 at the end of the axis. -/
def longer : List UInt8 := [n 10, n 20, 21, n 100, n 40, n 1, 16, 6, n 50, 7]

/-! ## DICTs -/

/-- A real number after its first byte, and how many bytes it has. -/
def real (isCff2 : Bool) (bytes : List UInt8) : Read (Rat × Nat) := Dict.readReal isCff2 (.ofFile ⟨bytes.toArray⟩) 0

/-! ## Contours and subroutines -/

/-- spec 064 FR2: a contour of one point draws nothing, and a last point that is the first one is there once. -/
theorem ends_of_contours :
    let get (charString : List UInt8) := (glyphAt (cff [[14], charString]) #[] 1).toOption.map fun o =>
      (o.points.toList.map fun p => (p.x, p.y), o.ends.toList)
    get [n 1, 22, n 2, n 3, 21, n 9, 6, n 5, 22, 14] = some ([(3, 3), (12, 3)], [1]) ∧
    -- a line that goes nowhere
    get [n 1, 22, n 0, 6, n 2, n 3, 21, n 9, 6, 14] = some ([(3, 3), (12, 3)], [1]) ∧
    get [n 0, 22, n 9, n 9, n (-9), n (-9), 6, n 4, 22, n 5, 6, 14] = some ([(0, 0), (9, 0), (9, 9), (0, 9), (4, 0), (9, 0)], [3, 5]) := by
  decide +kernel

/-- spec 064 FR2: a contour of one point where the one before it ends takes nothing from that, at the end of a glyph and before another
contour. -/
theorem points_after_a_contour :
    let get (charString : List UInt8) := (glyphAt (cff [[14], charString]) #[] 1).toOption.map fun o =>
      (o.points.toList.map fun p => (p.x, p.y), o.ends.toList)
    get [n 0, 22, n 10, n 0, n 0, n 20, 5, n 0, n 0, 21, 14] = some ([(0, 0), (10, 0), (10, 20)], [2]) ∧
    get [n 0, 22, n 10, n 0, n 0, n 20, 5, n 0, n 0, 21, n 4, 22, n 5, 6, 14] =
      some ([(0, 0), (10, 0), (10, 20), (14, 20), (19, 20)], [2, 4]) := by
  decide +kernel

/-- spec 064 FR2: the subroutines of a font are where its Private DICT says, counted from its own beginning. -/
theorem subroutines_of_a_private_dict :
    points (cff [[14], [n 0, 22, n 9, n (-107), 10, 14]] [] [n 2, 19] (afterPrivate := index [[6, 11]])) =
      some [(0, 0), (9, 0)] := by
  decide +kernel

/-- spec 064 FR1: of `CFF ` and `CFF2` in one font `CFF2` counts, as in engines, but not one whose major version is not known: it is as if it
were missing (`otff#table-version-numbers/29`). One of them counts without `glyf` in a font that says it is one of version 1.0, too. -/
theorem both_versions :
    points ((((cff [[14], triangle]).set! 0 0).set! 1 1).set! 2 0 |>.set! 3 0) = some [(0, 0), (9, 0), (9, 9), (0, 9)] ∧
    points (cff2 [[], longer] (others := [("CFF ", [])])) = some [(10, 20), (110, 20), (110, 70)] ∧
    fault (glyphAt (cff [[14], triangle] (others := [("CFF2", [])])) #[] 1) = some (.broken "a read beyond the end") ∧
    points (cff [[14], triangle] (others := [("CFF2", [3, 0, 5, 0, 0])])) = some [(0, 0), (9, 0), (9, 9), (0, 9)] ∧
    fault (glyphAt (fontFile (Tag.of "OTTO").code [("head", headTable 1000 100), ("CFF ", [2, 0, 4, 1])]) #[] 1) =
      some (.broken "a font without outlines and bitmaps") := by
  decide +kernel

end Fonts.Cff.Test
