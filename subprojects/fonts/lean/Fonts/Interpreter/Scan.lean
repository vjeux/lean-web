import Raster.Curve
import Raster.Winding

/-!
# The scan converter

Which pixels a grid-fitted outline turns on (`ttch01#the-scan-converter`, `tt_instructions#scantype`), by six rules. Rules 1 and 2 look at the centers of pixels.
The others turn on one of two neighbors when a part of the glyph goes through between their centers: that is a dropout
(`ttch01#what-is-a-dropout`, `ttch01#preventing-dropouts`).

Curves are halved `halvings` times and then stand for their chords, as everywhere in this library.
-/

namespace Fonts.TrueType.Scan

open Raster

/-- Where edges cross a line, and in which direction: up counts 1 and down -1. The line is that of all points with this y, or for `isColumn` with this x.
An edge has its lower end and not its upper one, so that a corner counts once. -/
def crossings (edges : List Edge) (isColumn : Bool) (at_ : Rat) : List (Rat × Int) :=
  let turn (p : Point) : Rat × Rat := if isColumn then (p.y, p.x) else (p.x, p.y)
  let all := edges.filterMap fun e =>
    let ((ax, ay), (bx, by_)) := (turn e.a, turn e.b)
    if ay ≤ at_ ∧ at_ < by_ then some (ax + (bx - ax) * (at_ - ay) / (by_ - ay), 1)
    else if by_ ≤ at_ ∧ at_ < ay then some (ax + (bx - ax) * (at_ - ay) / (by_ - ay), -1)
    else none
  all.mergeSort fun a b => a.1 ≤ b.1

/-- The parts of a line that are inside, by the number of times that the outline goes around them: each from where that number stops to be 0 to where it is
0 again. -/
def spans (all : List (Rat × Int)) : List (Rat × Rat) := go 0 0 all
where go (winding : Int) (start : Rat) : List (Rat × Int) → List (Rat × Rat)
  | [] => []
  | (x, d) :: rest =>
    let next := winding + d
    if winding = 0 then go next x rest
    else if next = 0 then (start, x) :: go 0 x rest
    else go next start rest

/-- The center of a pixel by its number. -/
def center (k : Int) : Rat := (k : Rat) + 1 / 2

/-- Rules 1 and 2: whether the center of a pixel is inside of the outline or on it. -/
def isOn (edges : List Edge) (i j : Int) : Bool :=
  let (x, y) := (center i, center j)
  (spans (crossings edges false y)).any (fun (a, b) => a ≤ x && x ≤ b) || edges.any fun e =>
    -- on an edge itself: a level one is not crossed by the line of its own height
    let cross := (e.b.x - e.a.x) * (y - e.a.y) - (e.b.y - e.a.y) * (x - e.a.x)
    cross = 0 && min e.a.x e.b.x ≤ x && x ≤ max e.a.x e.b.x && min e.a.y e.b.y ≤ y && y ≤ max e.a.y e.b.y

/-- How dropouts are treated: not at all (rules 1 and 2), by rule 3 or 5, and in both cases also for stubs or not (rules 4 and 6). -/
structure Dropout where
  isSmart : Bool := false
  hasStubs : Bool := true
deriving Repr, DecidableEq, Inhabited

/-- What the number of `SCANTYPE` says (`tt_instructions#scantype:1`). -/
def dropout? (scanType : Nat) : Option Dropout := match scanType with
  | 0 => some {}
  | 1 => some { hasStubs := false }
  | 4 => some { isSmart := true }
  | 5 => some { isSmart := true, hasStubs := false }
  | _ => none

/-- Whether dropouts are looked for at all, by the word of `SCANCTRL` (`tt_instructions#scan-conversion-control`,
`tt_instructing_glyphs#choosing-a-scan-conversion-setting`): a threshold of FF is for all sizes, and one of 0 for none, whatever the other bits say. With another
one, one of bits 8 to 10 turns that on when its condition holds, and one of bits 11 to 13 turns it off when its own does not. -/
def isDropoutOn (scanControl : Nat) (ppem : Rat) (isRotated isStretched : Bool) : Bool :=
  let most := scanControl % 0x100
  let isSmall := ppem ≤ most
  let bit := scanControl.testBit
  if most = 0xFF then true
  else if most = 0 then false
  else ((bit 8 && isSmall) || (bit 9 && isRotated) || (bit 10 && isStretched)) &&
    !((bit 11 && !isSmall) || (bit 12 && !isRotated) || (bit 13 && !isStretched))

/-- The number of a pixel whose center is the last one before a place, or at it. -/
def before (x : Rat) : Int := (x - 1 / 2).floor

/-- The part of a line between two centers that are neighbors: whether something inside of the outline begins and ends there. -/
def between (edges : List Edge) (isColumn : Bool) (line : Rat) (k : Int) : List (Rat × Rat) :=
  (spans (crossings edges isColumn line)).filter fun (a, b) => center k < a && b < center (k + 1)

/-- Whether what goes through between two centers goes on to both sides: the three other lines of the square on each side are crossed twice in all. If the
two parts of the outline meet there, that is a stub (`tt_instructions#scantype`, rules 4 and 6). -/
def goesOn (edges : List Edge) (isColumn : Bool) (row k : Int) : Bool :=
  let side (next : Int) : Bool :=
    let all := (crossings edges isColumn (center next)).filter fun (a, _) => center k ≤ a && a ≤ center (k + 1)
    -- the lines across, between the row and the next one
    let across := fun (at_ : Int) => (crossings edges (!isColumn) (center at_)).filter fun (a, _) =>
      min (center row) (center next) ≤ a && a ≤ max (center row) (center next)
    all.length + (across k).length + (across (k + 1)).length ≥ 2
  side (row - 1) && side (row + 1)

/-- The pixels that dropouts add, of those with these numbers: for each two neighbors that are both off, the left or the lower one by rule 3, and by rule 5 the
one that is nearer to the middle of what goes through. -/
def added (d : Dropout) (edges : List Edge) (isColumn : Bool) (row k : Int) : List Int :=
  let on (at_ : Int) : Bool := if isColumn then isOn edges row at_ else isOn edges at_ row
  match between edges isColumn (center row) k with
  | [] => []
  | parts =>
    if on k || on (k + 1) || (!d.hasStubs && !goesOn edges isColumn row k) then []
    else parts.map fun (a, b) => if d.isSmart && (a + b) / 2 > center k + 1 / 2 then k + 1 else k

/-- The pixels of an outline from (left, bottom) on, `width` across and `height` up: row by row from the bottom, whether each is on. Coordinates are in pixels
and y goes up. -/
def convert (outline : Path) (dropout? : Option Dropout) (left bottom : Int) (width height : Nat) (halvings : Nat := 6) : Array (Array Bool) := Id.run do
  let edges := outline.flatten halvings
  let mut rows := (Array.range height).map fun (j : Nat) => (Array.range width).map fun (i : Nat) => isOn edges (left + i) (bottom + j)
  if let some d := dropout? then
    let set := fun (rows : Array (Array Bool)) (i j : Int) =>
      if left ≤ i ∧ i < left + width ∧ bottom ≤ j ∧ j < bottom + height then rows.modify (j - bottom).toNat (·.set! (i - left).toNat true) else rows
    for j in [0:height] do
      for i in [0:width + 1] do
        for k in added d edges false (bottom + j) (left - 1 + i) do rows := set rows k (bottom + j)
    for i in [0:width] do
      for j in [0:height + 1] do
        for k in added d edges true (left + i) (bottom - 1 + j) do rows := set rows (left + i) k
  return rows

end Fonts.TrueType.Scan
