import Raster.Curve
import Raster.Winding

/-!
# The scan converter

Which pixels a grid-fitted outline turns on (`ttch01#the-scan-converter`, `tt_instructions#scantype`), by six rules. Rules 1 and 2 look at the centers of pixels.
The others turn on one of two neighbors when a part of the glyph goes through between their centers: that is a dropout
(`ttch01#what-is-a-dropout`, `ttch01#preventing-dropouts`).

A glyph has its contours, by rule 2. So all rules ask the same thing of a line through centers: which closed parts of it belong to the glyph, be they inside of it or on a contour. What only touches such a line is on it, from above and
from below (`docs/open-points.md`), and the order of contours does not matter. Everything here is about rows; a column is a row of the outline with x and y exchanged.

Curves are halved `halvings` times and then stand for their chords, as everywhere in this library.
-/

namespace Fonts.TrueType.Scan

open Raster

/-- The edges with x and y exchanged. -/
def turned (edges : List Edge) : List Edge := edges.map fun ⟨a, b⟩ => ⟨⟨a.y, a.x⟩, ⟨b.y, b.x⟩⟩

/-- Where edges cross a line, and in which direction: up counts 1 and down -1. The line is that of all points with this y. An edge has its lower end and not its upper one, so that a corner counts once: what the line goes through is what
is just above it.
[`ttch01#the-scan-converter/8-13,15,16`] -/
def crossings (edges : List Edge) (at_ : Rat) : List (Rat × Int) :=
  let all := edges.filterMap fun ⟨a, b⟩ =>
    let x := a.x + (b.x - a.x) * (at_ - a.y) / (b.y - a.y)
    if a.y ≤ at_ ∧ at_ < b.y then some (x, 1) else if b.y ≤ at_ ∧ at_ < a.y then some (x, -1) else none
  all.mergeSort fun a b => a.1 ≤ b.1

/-- The parts of a line that are inside, by the number of times that the outline goes around them: each from where that number stops to be 0 to where it is
0 again.
[`ttch01#the-scan-converter/7,14`] -/
def inside (all : List (Rat × Int)) : List (Rat × Rat) := go 0 none all
where go (winding : Int) (start? : Option Rat) : List (Rat × Int) → List (Rat × Rat)
  | [] => []
  | (x, d) :: rest =>
    let start := start?.getD x
    if winding + d = 0 then (start, x) :: go 0 none rest else go (winding + d) (some start) rest

/-- Parts that have a place in common as one, from the first to the last. -/
def joined (all : List (Rat × Rat)) : List (Rat × Rat) :=
  let sorted := all.mergeSort fun a b => a.1 ≤ b.1
  (sorted.foldl (init := []) fun done (a, b) => match done with
    | (from_, to) :: rest => if a ≤ to then (from_, max to b) :: rest else (a, b) :: done
    | [] => [(a, b)]).reverse

/-- The closed parts of a line that belong to the glyph. What is inside above the line or on both sides of it is between `crossings`, and what is only below ends at the line with corners, each of them the beginning of an edge, or with edges
that lie on it. -/
def parts (edges : List Edge) (at_ : Rat) : List (Rat × Rat) :=
  let ends := edges.filterMap fun ⟨a, b⟩ => if a.y = at_ then some (if b.y = at_ then (min a.x b.x, max a.x b.x) else (a.x, a.x)) else none
  joined (inside (crossings edges at_) ++ ends)

/-- Whether some of these parts have a place between two others, these included. -/
def touches (all : List (Rat × Rat)) (from_ to : Rat) : Bool := all.any fun (a, b) => a ≤ to && from_ ≤ b

/-- The center of a pixel by its number. -/
def center (k : Int) : Rat := (k : Rat) + 1 / 2

/-- Rules 1 and 2: whether the center of a pixel is inside of the outline or on it, by the parts of its line.
[`tt_instructions#scantype/16,17`, `ttch01#the-scan-converter/3,5,6`] -/
def isOn (all : List (Rat × Rat)) (k : Int) : Bool := touches all (center k) (center k)

/-- How dropouts are treated: not at all (rules 1 and 2), by rule 3 or 5, and in both cases also for stubs or not (rules 4 and 6). -/
structure Dropout where
  isSmart : Bool := false
  hasStubs : Bool := true
deriving Repr, DecidableEq, Inhabited

/-- What the number of `SCANTYPE` says (`tt_instructions#scantype/29`).
[`tt_instructions#scantype/5,7-14,19,26`, `ttch01#preventing-dropouts/17`, `ttch01#the-scan-converter/2`] -/
def dropout? (scanType : Nat) : Option Dropout := match scanType with
  | 0 => some {}
  | 1 => some { hasStubs := false }
  | 4 => some { isSmart := true }
  | 5 => some { isSmart := true, hasStubs := false }
  | _ => none

/-- Whether dropouts are looked for at all, by the word of `SCANCTRL` (`tt_instructions#scan-conversion-control`,
`tt_instructing_glyphs#choosing-a-scan-conversion-setting`): a threshold of FF is for all sizes, and one of 0 for none, whatever the other bits say. With another
one, one of bits 8 to 10 turns that on when its condition holds, and one of bits 11 to 13 turns it off when its own does not.
[`tt_instructing_glyphs#choosing-a-scan-conversion-setting/4-8`, `tt_instructions#scan-conversion-control/5-7,9-14,16-22,25`, `tt_instructions/For example/1`, `ttch01#preventing-dropouts/18`] -/
def isDropoutOn (scanControl : Nat) (ppem : Rat) (isRotated isStretched : Bool) : Bool :=
  let most := scanControl % 0x100
  let isSmall := ppem ≤ most
  let bit := scanControl.testBit
  if most = 0xFF then true
  else if most = 0 then false
  else ((bit 8 && isSmall) || (bit 9 && isRotated) || (bit 10 && isStretched)) &&
    !((bit 11 && !isSmall) || (bit 12 && !isRotated) || (bit 13 && !isStretched))

/-- Whether what goes through between the centers of the pixels `k` and `k + 1` of a row goes on to both sides (`tt_instructions#scantype`, rules 4 and 6). On each side the line between them makes a square with a part of two columns and
of the next row. Both centers are outside, so these three are crossed twice, or more often, when a part of them belongs to the glyph. If the two contours meet before, that is a stub.
[`tt_instructions#scantype/20-23,27,28`, `ttch01#preventing-dropouts/8,9,12-15`] -/
def goesOn (edges : List Edge) (row k : Int) : Bool :=
  let side (next from_ to : Int) : Bool := touches (parts edges (center next)) (center k) (center (k + 1)) ||
    [k, k + 1].any fun column => touches (parts (turned edges) (center column)) (center from_) (center to)
  side (row - 1) (row - 1) row && side (row + 1) row (row + 1)

/-- Whether a dropout turns on the pixel `i` of a row whose parts are `all`: something goes through between its center and the one before it or behind it, and both are off. Of the two it is the left one by rule 3, which is the lower one in
a column, and by rule 5 the one that is nearer to the middle of what goes through, or the left one if both are as near (`docs/open-points.md`).
[`tt_instructions#scantype/18,25`, `ttch01#preventing-dropouts/6,7,11`, `ttch01#what-is-a-dropout/1`] -/
def isDropout (d : Dropout) (edges : List Edge) (all : List (Rat × Rat)) (row i : Int) : Bool := [i - 1, i].any fun k =>
  let own := if isOn all k || isOn all (k + 1) then [] else all.filter fun part => touches [part] (center k) (center (k + 1))
  own.any (fun (a, b) => i = if d.isSmart && (a + b) / 2 > center k + 1 / 2 then k + 1 else k) && (d.hasStubs || goesOn edges row k)

/-- The pixels of an outline from (left, bottom) on, `width` across and `height` up: row by row from the bottom, whether each is on. Coordinates are in pixels
and y goes up. -/
def convert (outline : Path) (dropout? : Option Dropout) (left bottom : Int) (width height : Nat) (halvings : Nat := 6) : Array (Array Bool) :=
  let edges := outline.flatten halvings
  let columns := (Array.range width).map fun (i : Nat) => parts (turned edges) (center (left + i))
  (Array.range height).map fun (j : Nat) =>
    let row := parts edges (center (bottom + j))
    columns.mapIdx fun i column => isOn row (left + i) ||
      dropout?.any fun d => isDropout d edges row (bottom + j) (left + i) || isDropout d (turned edges) column (left + i) (bottom + j)

end Fonts.TrueType.Scan
