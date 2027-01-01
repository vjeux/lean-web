import Fonts.Layout.Shape
import Fonts.Math.Constants
import Fonts.Math.Stretch
import Fonts.Run.Metrics

/-!
# What `MATH` says, for whoever asks

The part `mathematics` of the request `said` (`Fonts.Run.Said`): the constants of a font and what it says of a glyph, with `"heights": [0, 700]` for the kerning at these heights and for what the glyph
grows to at these sizes, and with `"ppem": 12` the corrections for so many pixels.

`"boxes": [[700, 20], [480, 210]], "script": 77, "level": 1, "style": "display", "isBox": true` asks where the parts of formulas stand that are made of two boxes, each with its height above and its depth
below its baseline: the first one is a base, an operator, a numerator or what is under a bar, and the second one a script, a limit, a denominator or what is below. The glyph is the base then, and
`script` that of the second box; `isBox` is for a base that is a box of its own, and `style` can be `cramped` too.
-/

namespace Fonts.Run

open Protocol MathTable

/-- What a glyph becomes at a size: a glyph, or parts with the place of each and the correction of all of them. -/
private def grownJson : Grown → Json
  | .glyph id => .num id
  | .parts all correction => .obj [("parts", .arr (all.map fun p => .arr [.num p.glyph, fraction p.offset, fraction p.advance])), ("correction", fraction correction)]

/-- What a font has for a glyph that grows in a direction: its variants with their sizes, its parts with their connectors, advances and flags, and the correction of all of these. -/
private def growingJson (t : MathVariants) (s : Layout.Setting) (isVertical : Bool) (glyph : Nat) : Read Json := do
  let some c ← t.construction? isVertical glyph | return .null
  let assembly? ← c.glyphAssemblyOffset.get?
  let parts ← match assembly? with
    | some a => a.partRecords.toArray
    | none => pure #[]
  let list (all : List Nat) : Json := .arr (all.map fun (n : Nat) => .num n)
  return .obj [("variants", .arr ((← c.mathGlyphVariantRecords.toArray).toList.map fun v => list [v.variantGlyph, v.advanceMeasurement])),
    ("parts", .arr (parts.toList.map fun p => list [p.glyphID, p.startConnectorLength, p.endConnectorLength, p.fullAdvance, p.partFlags])),
    ("correction", ← match assembly? with | some a => fraction <$> a.italicsCorrection.across s | none => pure .null)]

/-- What is asked about two boxes. -/
structure Parts where
  one : InkBox
  two : InkBox
  script : Nat := 0
  level : Nat := 1
  style : MathStyle := {}
  isBox : Bool := false

/-- Where the parts of each kind of formula stand that is made of two boxes. `widthOf` is the advance of a glyph, and `line` what a line of text has above and below its baseline, and its gap. -/
private def formulaJson (m : Source) (k : Constant → Rat) (p : Parts) (glyph : Nat) (widthOf : Nat → Read Rat) (line : Rat × Rat × Rat) : Read Json := do
  let pair (x : Rat × Rat) : Json := .arr [fraction x.1, fraction x.2]
  let three (x : Rat × Rat × Rat) : Json := .arr [fraction x.1, fraction x.2.1, fraction x.2.2]
  let box? := if p.isBox || (← m.isExtended glyph) then some p.one else none
  let (up, down) := (superscriptShift k p.style p.two box?, subscriptShift k p.two box?)
  let (width, correction) := (← widthOf glyph, ← m.italicsCorrection glyph)
  let places := scriptPlaces width correction (← m.superscriptKern glyph p.script up (-p.two.depth) p.one.height) (← m.subscriptKern glyph p.script down p.two.height (-p.one.depth))
  let bar := radicalBar k p.style p.one
  return .obj [
    ("scale", fraction (scriptScale k p.level)), ("features", .arr ((formFeatures p.level (isFlattened k p.one.height)).map fun (tag, value) => .arr [.str tag, .num value])),
    ("superscript", .arr [fraction places.1, fraction up]), ("subscript", .arr [fraction places.2, fraction down]), ("both", pair (scriptShifts k p.two p.two up down)),
    ("scriptWidth", fraction (scriptWidth k (← widthOf p.script))), ("beforeUpright", fraction (runWidth width correction true)),
    ("limits", pair (upperLimitShift k p.one p.two, lowerLimitShift k p.one p.two)), ("limitMoves", pair (limitMoves correction)), ("stack", pair (stackShifts k p.style p.one p.two)),
    ("fraction", pair (numeratorShift k p.style p.one, denominatorShift k p.style p.two)), ("rule", pair (fractionRule k)), ("skewed", pair (skewedFraction k p.one p.two)),
    ("besideStretched", pair (aboveStretchedShift k p.one p.two, belowStretchedShift k p.one p.two)), ("overbar", three (overbar k p.one)), ("underbar", three (underbar k p.one)),
    ("root", .arr [three bar, fraction (radicalSize k p.style p.one), pair (radicalDegree k (radicalSize k p.style p.one) (← widthOf p.script) p.two.depth)]),
    ("accent", pair (accentMove (← m.topAccent glyph width) (← m.topAccent p.script (← widthOf p.script)), accentRise k p.one.height)),
    ("operator", fraction (operatorSize k p.style (p.one.height + p.one.depth))), ("isSubFormula", .bool (isSubFormula k (p.one.height + p.one.depth))),
    ("lineGrowth", pair (lineGrowth k line.1 line.2.1 line.2.2 p.one))]

/-- What `MATH` says: its constants in the order of the table, and for a glyph its corrections, the place for an accent, its kerning at each corner at some heights, what it can grow with, and what it
becomes at some sizes, up and along the line, by the steps of OpenType and as web pages stretch it; and where the parts of formulas stand that are made of two boxes. -/
def mathematics? (f : Font) (place : Coordinates) (ppem? : Option Nat) (glyph : Nat) (heights : List Rat) (parts? : Option Parts) : Read (Option Json) := do
  let some m ← source? f place ppem? ppem? | return none
  let widthOf (glyph : Nat) : Read Rat := do Shaping.advance f place (← f.horizontalMetrics) (← f.hvar?) (f.outlines place).toOption false glyph
  let width ← widthOf glyph
  let kerns ← [Corner.topRight, .topLeft, .bottomRight, .bottomLeft].mapM fun corner => heights.mapM fun h => return fraction (← m.kernAt glyph corner h)
  let grown (isVertical : Bool) : Read Json := do
    let some t := m.variants? | return .null
    return .arr (← heights.mapM fun size => return grownJson (← t.grow m.setting isVertical glyph size))
  -- as a web page stretches the glyph, up as if it were too small itself
  let stretched (isVertical : Bool) : Read Json := do
    return .arr (← heights.mapM fun size => return optional (← m.stretch isVertical glyph (if isVertical then 0 else width) size) grownJson)
  let growing (isVertical : Bool) : Read Json := do
    let some t := m.variants? | return .null
    growingJson t m.setting isVertical glyph
  let values? ← m.values?
  let formula ← match values?, parts? with
    | some k, some p => do
      let line ← f.lineMetrics place .openType
      formulaJson m k p glyph widthOf (line.ascender, line.descender, line.gap)
    | _, _ => pure .null
  return some (.obj [
    ("constants", optional values? fun k => .arr (Constant.all.map fun c => fraction (k c))), ("italics", fraction (← m.italicsCorrection glyph)),
    ("accent", fraction (← m.topAccent glyph width)), ("extended", .bool (← m.isExtended glyph)), ("kerns", .arr (kerns.map .arr)), ("up", ← grown true), ("along", ← grown false),
    ("stretchedUp", ← stretched true), ("stretchedAlong", ← stretched false), ("width", fraction (← m.stretchedWidth glyph widthOf)),
    ("growsUp", ← growing true), ("growsAlong", ← growing false), ("least", optional m.variants? fun t => .num (t.minConnectorOverlap : Nat)), ("formula", formula)])

/-- The two boxes of a request, with what else it says of them. -/
def partsOf (request : Json) : Option Parts := do
  let [one, two] ← (← request.field? "boxes").arr? | none
  let box (b : Json) : Option InkBox := do
    let [height, depth] ← b.arr? | none
    return { height := ((← height.int?) : Rat), depth := ((← depth.int?) : Rat) }
  let number (name : String) (default : Nat) : Nat := ((request.field? name).bind Json.nat?).getD default
  let style := ((request.field? "style").bind Json.str?).getD ""
  return { one := ← box one, two := ← box two, script := number "script" 0, level := number "level" 1, style := { isDisplay := style == "display", isCramped := style == "cramped" }
           isBox := request.field? "isBox" == some (.bool true) }

end Fonts.Run
