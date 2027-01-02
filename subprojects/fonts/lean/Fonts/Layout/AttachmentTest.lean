import Fonts.Script.Test

/-!
# Glyphs that hang on each other

What the page `gpos` says of joined glyphs and of marks, in fonts that are made for it, where a later lookup attaches what an earlier one did.
-/

namespace Fonts.Layout.AttachmentTest

open Fonts.FileTest Fonts.Script.Test

/-- A lookup that joins glyphs of one width, 100: each has its entry on the left and its exit on the right, at a height of its own. -/
def joins (flag : Int) (own : List (Int × Int × Int)) : List UInt8 :=
  let count : Int := own.length
  let places := (List.range own.length).flatMap fun (k : Nat) => [6 + 4 * count + 12 * (k : Int), 12 + 4 * count + 12 * (k : Int)]
  let anchors := own.flatMap fun (_, entry, exit) => [1, 0, entry, 1, 100, exit]
  words [3, flag, 1, 8] ++ words ([1, 6 + 16 * count, count] ++ places ++ anchors) ++ words ([1, count] ++ own.map (·.1))

/-- The glyphs 1 and 3 are letters and 2 a mark between them, all of them 100 wide. -/
def placed (positions : List (String × List UInt8)) (text : List Nat) : Option (List (Nat × Rat × Rat)) :=
  let font := fontWith "latn" [0x61, 0x301, 0x62] 0 [] (width := fun _ => 100) (marks := (2, 2)) (positions := positions)
  (do (← Font.ofFile font).layout #[] text { script := "Latn", direction := .leftToRight } : Read (List PlacedGlyph)).toOption.map (·.map fun g => (g.glyph, g.x, g.y))

/-- spec 064 FR6: the advance of the first of two joined glyphs changes "so that the anchors are aligned", and across the line one of the two moves (`gpos#lookup-type-3-subtable-cursive-attachment-positioning`). When a second lookup joins
two letters over a mark that the first one had joined with both, the anchors of the two letters are at one point all the same: the exit at 100 of a letter that stands at 0, and the entry of the other one. That one goes to the height that
the last lookup says, and the mark stays with the first letter. -/
def joints_over_a_mark : Bool :=
  let each := joins 0 [(1, 1, 10), (2, 5, 50), (3, 2, 20)]
  placed [("curs", each)] [0x61, 0x301, 0x62] = some [(1, 0, 0), (2, 100, 5), (3, 200, 53)] &&
  placed [("curs", each), ("curs", joins 8 [(1, 100, 1000), (3, 200, 2000)])] [0x61, 0x301, 0x62] = some [(1, 0, 0), (2, 0, 5), (3, 100, 800)]

/-- spec 064 FR6: a letter that is joined to the mark that hangs on it lets that one go, and it "keeps its initial position in the cross-stream direction relative to the baseline", as the last glyph of a sequence does by a lookup with
`RIGHT_TO_LEFT` (`gpos#lookup-type-3-subtable-cursive-attachment-positioning`). How many other glyphs stand on the line changes nothing. -/
def a_letter_on_its_mark : Bool :=
  let positions := [("mark", markOn 2 5 6 1 50 500), ("mark", joins 1 [(1, 1, 10), (2, 5, 50)])]
  placed positions [0x61, 0x301] = some [(1, 0, -5), (2, 100, 0)] &&
  (placed positions ([0x61, 0x301] ++ List.replicate 9 0x62)).map (·.take 2) = some [(1, 0, -5), (2, 100, 0)]

#guard joints_over_a_mark
#guard a_letter_on_its_mark

end Fonts.Layout.AttachmentTest
