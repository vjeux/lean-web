import Fonts.Rules.Cff

/-!
# What alignment zones and stem widths do with a stem

What the page `cff2` says of them (`cff2#privatedict-hinting-operators`), for whoever fits a glyph to a grid. A font with `CFF ` has the same operators in its Private DICT, with the same numbers and defaults (#5176 §15, Table 23).
-/

namespace Fonts.Cff

/-- The zone that an edge is in: the upper edge of a stem can be in one at the top of glyphs, and the lower one in one at the bottom. `blueFuzz` makes each of them that much larger on both sides.
[`cff2#privatedict-hinting-operators/15,37,99-103,107,108`] -/
def zoneOf? (all : List AlignmentZone) (blueFuzz edge : Rat) (isUpper : Bool) : Option AlignmentZone :=
  all.find? fun z => z.isBottom ≠ isUpper && z.low - blueFuzz ≤ edge && edge ≤ z.high + blueFuzz

/-- How far an edge is beyond the flat place of its zone: above it at the top, and below it at the bottom. One on the other side of it, which `blueFuzz` can let in, is not beyond it. -/
def AlignmentZone.overshoot (z : AlignmentZone) (edge : Rat) : Rat := max 0 (if z.isBottom then z.flat - edge else edge - z.flat)

/-- Whether an edge in a zone goes to the flat place at a size, whose pixels for a unit are `scale`: below the size of `blueScale` always, and from there on for one that is less than `blueShift` beyond that place and less than half a pixel.
[`cff2#privatedict-hinting-operators/66-69,71,73,75,86,89,90,92,93`] -/
def isSuppressed (z : AlignmentZone) (blueScale blueShift scale edge : Rat) : Bool :=
  let far := z.overshoot edge
  scale < blueScale || (far < blueShift && far * scale < 1 / 2)

/-- The `blueScale` with which that ends at a size in points, for a device with 300 dots for an inch and an em of 1,000 units, and the size that belongs to one (`cff2#privatedict-hinting-operators/80,83`). -/
def blueScaleOf (pointSize : Rat) : Rat := (pointSize - 49 / 100) / 240
def pointSizeOf (blueScale : Rat) : Rat := blueScale * 240 + 49 / 100

/-- The one of some numbers that is nearest to a place, and of two that are as near the first. -/
private def nearest? {α : Type} (all : List α) (far : α → Rat) : Option α := all.foldl (init := none) fun best x => match best with
  | some y => if far x < far y then some x else some y
  | none => some x

/-- The zone of the family in the place of the own one while both are less than a pixel apart.
[`cff2#privatedict-hinting-operators/40,42,48-50,53-56,59,61,63`] -/
def familyZone (family : List AlignmentZone) (scale : Rat) (own : AlignmentZone) : AlignmentZone :=
  let far (z : AlignmentZone) : Rat := (z.flat - own.flat).abs
  ((nearest? (family.filter (·.isBottom = own.isBottom)) far).filter fun z => far z * scale < 1).getD own

/-- The width of a stem: the common one that is nearest to it, if both are less than a pixel apart. The page says that their difference is small, and has no number for that (`docs/open-points.md`).
[`cff2#privatedict-hinting-operators/110,111,113,114,116,117,119,120,124,128,130,134,136,144`, `errata#/12`] -/
def stemWidth (common : List Rat) (scale width : Rat) : Rat :=
  let far (x : Rat) : Rat := (x - width).abs
  ((nearest? common far).filter fun x => far x * scale < 1).getD width

/-- What a Private DICT says of all stems of its glyphs. -/
structure Alignment where
  zones : List AlignmentZone
  family : List AlignmentZone
  blueScale : Rat
  blueShift : Rat
  blueFuzz : Rat
  /-- The common widths of stems that lie and of those that stand: the dominant one first. -/
  lying : List Rat
  standing : List Rat
deriving Repr, DecidableEq, Inhabited

def Alignment.of (d : Dict) : Read Alignment := do
  let deltas (operator : Nat) : List Rat := (d.deltas operator).toList
  let number (operator : Nat) : Read Rat := return (← d.number? privateDefaults operator).getD 0
  return {
    zones := Cff.zones (deltas PrivateDict2.BlueValues) (deltas PrivateDict2.OtherBlues), family := Cff.zones (deltas PrivateDict2.FamilyBlues) (deltas PrivateDict2.FamilyOtherBlues)
    blueScale := ← number PrivateDict2.BlueScale, blueShift := ← number PrivateDict2.BlueShift, blueFuzz := ← number PrivateDict2.BlueFuzz
    lying := (d.get? PrivateDict2.StdHW).elim [] (·.toList) ++ deltas PrivateDict2.StemSnapH, standing := (d.get? PrivateDict2.StdVW).elim [] (·.toList) ++ deltas PrivateDict2.StemSnapV }

/-- Where the lower or the upper edge of a stem that lies goes at a size: to the flat place of its zone, or as far beyond that as it is. An edge in no zone stays. -/
def Alignment.placeOf (a : Alignment) (scale edge : Rat) (isUpper : Bool) : Rat := match zoneOf? a.zones a.blueFuzz edge isUpper with
  | none => edge
  | some z =>
    let flat := (familyZone a.family scale z).flat
    if isSuppressed z a.blueScale a.blueShift scale edge then flat else flat + (edge - z.flat)

/-- A stem of a glyph at a size: its edges, where its zones put them, and its width by the common ones. An edge that stands alone is one of a stem without a width (`cff2#hints`). -/
structure AlignedStem where
  isHorizontal : Bool
  low? : Option (Rat × Rat) := none
  high? : Option (Rat × Rat) := none
  width? : Option Rat := none
deriving Repr, DecidableEq, Inhabited

def Alignment.stem (a : Alignment) (scale : Rat) (isHorizontal : Bool) (s : StemHint) : AlignedStem :=
  let to (edge : Rat) (isUpper : Bool) : Rat × Rat := (edge, if isHorizontal then a.placeOf scale edge isUpper else edge)
  match s with
  | .stem low high => { isHorizontal, low? := some (to low false), high? := some (to high true), width? := some (stemWidth (if isHorizontal then a.lying else a.standing) scale (high - low)) }
  | .edge at_ true => { isHorizontal, high? := some (to at_ true) }
  | .edge at_ false => { isHorizontal, low? := some (to at_ false) }

/-- The stems of a glyph at a size, `scale` pixels for a unit: those that lie, and then those that stand.
[`cff2#hints/2`, `cff2#introduction/6`] -/
def Table.stemsAt (t : Table) (glyph : Nat) (scale : Rat) : Read (List AlignedStem) := do
  let a ← Alignment.of (← t.font glyph).privateDict
  let steps := (← glyphSteps t glyph mostOperators).parts[0]?.getD #[]
  return [true, false].flatMap fun isHorizontal => (stemsOf steps isHorizontal).map (a.stem scale isHorizontal)

end Fonts.Cff
