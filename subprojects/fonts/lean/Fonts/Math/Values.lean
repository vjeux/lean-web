import Fonts.Gen.MathTable
import Fonts.Table.Head
import Fonts.Layout.Match
import Fonts.Layout.Position

/-!
# What `MATH` says of glyphs

The page `math`: how far a slanted glyph leans out of its advance, where an accent stands, which glyphs are shapes that grew, and how scripts are kerned. The layout of a formula is a client's,
which puts boxes together and asks for these (`math#overview`); where the parts of a formula stand is in `Fonts.Math.Constants`, and how a glyph grows in `Fonts.Math.Grow`.
-/

namespace Fonts.MathTable

open Layout Common

/-! ## Values (`math#mathvaluerecord`) -/

/-- A value in design units, with the correction of its device table for a size, in pixels per em. Which corrections are taken is up to a client, so that one that wants none gives no size
here.
[`math#mathvaluerecord/2,3,13,14`] -/
def MathValueRecord.at (r : MathValueRecord) (s : Setting) (ppem? : Option Nat) : Read Rat := return r.value + (← s.correction ppem? r.deviceOffset)

/-- A value along the line, and one up or down. -/
def MathValueRecord.across (r : MathValueRecord) (s : Setting) : Read Rat := r.at s s.xPpem?
def MathValueRecord.up (r : MathValueRecord) (s : Setting) : Read Rat := r.at s s.yPpem?

/-- What a font says of its formulas, at an instance and a size. Each of the three parts can be missing. -/
structure Source where
  setting : Setting
  constants? : Option MathConstants
  info? : Option MathGlyphInfo
  variants? : Option MathVariants

def source? (f : Font) (instance_ : Array Int := #[]) (xPpem? yPpem? : Option Nat := none) : Read (Option Source) := do
  let some (_, h) ← f.known? (.of "MATH") Header.read | return none
  return some { setting := { definitions := ← definitionsOf f, instance_, unitsPerEm := (← f.head).unitsPerEm, xPpem?, yPpem? }
                constants? := ← h.mathConstantsOffset.get?, info? := ← h.mathGlyphInfoOffset.get?, variants? := ← h.mathVariantsOffset.get? }

/-! ## Values by glyph -/

/-- The value of a glyph in a list that is in the order of a coverage table. A glyph behind the end of the list has none, as one that is not covered.
[`math#coverage-table/2`] -/
private def listed? (coverage : Link Coverage) (count glyph : Nat) (get : Nat → Read MathValueRecord) (s : Setting) : Read (Option Rat) := do
  let some c ← coverage.get? | return none
  let some k := coverageIndex (← c.ranges) glyph | return none
  if k < count then some <$> (← get k).across s else return none

/-- How far the top of a slanted glyph leans out of its advance, 0 for a glyph that the table has not (`math#mathitalicscorrectioninfo-table`).
[`math#mathitalicscorrectioninfo-table/1,4,7`] -/
def Source.italicsCorrection (m : Source) (glyph : Nat) : Read Rat := do
  let some info := m.info? | return 0
  let some t ← info.mathItalicsCorrectionInfoOffset.get? | return 0
  return (← listed? t.italicsCorrectionCoverageOffset t.italicsCorrectionCount glyph t.italicsCorrection.get m.setting).getD 0

/-- The place on a glyph where an accent is joined to it, as a base and as an accent: the middle of its advance where the table says nothing (`math#mathtopaccentattachment-table`).
[`math#mathtopaccentattachment-table/1,4`] -/
def Source.topAccent (m : Source) (glyph : Nat) (advance : Rat) : Read Rat := do
  let some info := m.info? | return advance / 2
  let some t ← info.mathTopAccentAttachmentOffset.get? | return advance / 2
  return (← listed? t.topAccentCoverageOffset t.topAccentAttachmentCount glyph t.topAccentAttachment.get m.setting).getD (advance / 2)

/-- Whether a glyph is a shape that grew (`math#extendedshapecoverage-table`): scripts beside it stand by the ink of all that is before them, and not by the shifts for a letter alone
(`math#extendedshapecoverage-table/9`).
[`math#extendedshapecoverage-table/1,2`, `math#mathglyphinfo-table/6`] -/
def Source.isExtended (m : Source) (glyph : Nat) : Read Bool := do
  let some info := m.info? | return false
  let some c ← info.extendedShapeCoverageOffset.get? | return false
  return (coverageIndex (← c.ranges) glyph).isSome

/-! ## What the corrections are for (`math#mathitalicscorrectioninfo-table`, `math#mathtopaccentattachment-table`) -/

/-- How wide a run of slanted glyphs is: with the correction of its last one before something upright.
[`math#mathitalicscorrectioninfo-table/13`] -/
def runWidth (advance correction : Rat) (isBeforeUpright : Bool) : Rat := if isBeforeUpright then advance + correction else advance

/-- How far the limits of an operator are moved to the right: the upper one by half of the operator's correction, and the lower one by as much to the left.
[`math#mathitalicscorrectioninfo-table/14`] -/
def limitMoves (correction : Rat) : Rat × Rat := (correction / 2, -(correction / 2))

/-- How far an accent is moved to the right over its base, so that the places where they are joined come together.
[`math#mathtopaccentattachment-table/7-9`] -/
def accentMove (base accent : Rat) : Rat := base - accent

/-! ## Kerning of scripts (`math#mathkerninfo-table`) -/

/-- The kerning at a height: the values are for the ranges between the heights, the first one below the first height, and the last one from the last height on.
[`math#mathkerninfo-table/42-45`] -/
def MathKern.at (t : MathKern) (s : Setting) (height : Rat) : Read Rat := do
  let heights ← (← t.correctionHeight.toArray).toList.mapM (·.up s)
  (← t.kernValues.get (heights.takeWhile (· ≤ height)).length).across s

/-- The corners of a glyph. -/
inductive Corner where
  | topRight | topLeft | bottomRight | bottomLeft
deriving DecidableEq, Repr, Inhabited

/-- The kerning of a glyph at a corner and a height above its own baseline: 0 for a glyph and a corner that the font has none for.
[`math#mathkerninfo-table/1,3,4,30,35,40`] -/
def Source.kernAt (m : Source) (glyph : Nat) (corner : Corner) (height : Rat) : Read Rat := do
  let some info := m.info? | return 0
  let some t ← info.mathKernInfoOffset.get? | return 0
  let some c ← t.mathKernCoverageOffset.get? | return 0
  let some k := coverageIndex (← c.ranges) glyph | return 0
  if k ≥ t.mathKernCount then return 0
  let r ← t.mathKernInfoRecords.get k
  let own := match corner with
    | .topRight => r.topRightMathKernOffset
    | .topLeft => r.topLeftMathKernOffset
    | .bottomRight => r.bottomRightMathKernOffset
    | .bottomLeft => r.bottomLeftMathKernOffset
  match ← own.get? with
  | some t => t.at m.setting height
  | none => return 0

/-- How much a superscript is kerned to its base: the two corners that meet are asked at the bottom of the script's box and at the top of the base's, and the smaller sum counts. `rise` is how
high the baseline of the script is above that of the base; `bottom` is from the script's baseline, and `top` from that of the base.
[`math#mathkerninfo-table/11-16`] -/
def Source.superscriptKern (m : Source) (base script : Nat) (rise bottom top : Rat) : Read Rat := do
  let at_ (height : Rat) : Read Rat := return (← m.kernAt base .topRight height) + (← m.kernAt script .bottomLeft (height - rise))
  return min (← at_ (rise + bottom)) (← at_ top)

/-- The same for a subscript, whose baseline is `drop` below that of the base: at the top of its box, and at the bottom of the base's.
[`math#mathkerninfo-table/19-24`] -/
def Source.subscriptKern (m : Source) (base script : Nat) (drop top bottom : Rat) : Read Rat := do
  let at_ (height : Rat) : Read Rat := return (← m.kernAt base .bottomRight height) + (← m.kernAt script .topLeft (height + drop))
  return min (← at_ (top - drop)) (← at_ bottom)

/-- Where a superscript and a subscript begin, from the left edge of their base: behind its advance, the superscript also behind the base's italics correction, and each with its kerning.
[`math#mathitalicscorrectioninfo-table/15`, `math#mathkerninfo-table/7,8`, `math/MathKern table/4`] -/
def scriptPlaces (advance correction superscriptKern subscriptKern : Rat) : Rat × Rat := (advance + correction + superscriptKern, advance + subscriptKern)

end Fonts.MathTable
