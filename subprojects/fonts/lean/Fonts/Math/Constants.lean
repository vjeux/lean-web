import Fonts.Math.Values

/-!
# Where the parts of a formula stand

The constants of `MathConstants` (`math#mathconstants-table`), and what each of them is for: a function takes the boxes of the parts and says how far one of them is moved. Boxes are of ink, and
heights go up from a baseline; what goes down is above 0 when it goes down. The values are those of the font of the base, in design units, and are scaled as the base is. Each function gives the
least move that keeps what the page asks for, which the theorem below it says.
-/

namespace Fonts.MathTable

open Layout Common

/-- The constants, by their names. -/
inductive Constant where
  | scriptPercentScaleDown
  | scriptScriptPercentScaleDown
  | delimitedSubFormulaMinHeight
  | displayOperatorMinHeight
  | mathLeading
  | axisHeight
  | accentBaseHeight
  | flattenedAccentBaseHeight
  | subscriptShiftDown
  | subscriptTopMax
  | subscriptBaselineDropMin
  | superscriptShiftUp
  | superscriptShiftUpCramped
  | superscriptBottomMin
  | superscriptBaselineDropMax
  | subSuperscriptGapMin
  | superscriptBottomMaxWithSubscript
  | spaceAfterScript
  | upperLimitGapMin
  | upperLimitBaselineRiseMin
  | lowerLimitGapMin
  | lowerLimitBaselineDropMin
  | stackTopShiftUp
  | stackTopDisplayStyleShiftUp
  | stackBottomShiftDown
  | stackBottomDisplayStyleShiftDown
  | stackGapMin
  | stackDisplayStyleGapMin
  | stretchStackTopShiftUp
  | stretchStackBottomShiftDown
  | stretchStackGapAboveMin
  | stretchStackGapBelowMin
  | fractionNumeratorShiftUp
  | fractionNumeratorDisplayStyleShiftUp
  | fractionDenominatorShiftDown
  | fractionDenominatorDisplayStyleShiftDown
  | fractionNumeratorGapMin
  | fractionNumDisplayStyleGapMin
  | fractionRuleThickness
  | fractionDenominatorGapMin
  | fractionDenomDisplayStyleGapMin
  | skewedFractionHorizontalGap
  | skewedFractionVerticalGap
  | overbarVerticalGap
  | overbarRuleThickness
  | overbarExtraAscender
  | underbarVerticalGap
  | underbarRuleThickness
  | underbarExtraDescender
  | radicalVerticalGap
  | radicalDisplayStyleVerticalGap
  | radicalRuleThickness
  | radicalExtraAscender
  | radicalKernBeforeDegree
  | radicalKernAfterDegree
  | radicalDegreeBottomRaisePercent
deriving DecidableEq, Repr, Inhabited

/-- All of them, in the order of the table. -/
def Constant.all : List Constant :=
  [.scriptPercentScaleDown, .scriptScriptPercentScaleDown, .delimitedSubFormulaMinHeight, .displayOperatorMinHeight, .mathLeading, .axisHeight, .accentBaseHeight, .flattenedAccentBaseHeight, .subscriptShiftDown, .subscriptTopMax, .subscriptBaselineDropMin, .superscriptShiftUp, .superscriptShiftUpCramped, .superscriptBottomMin, .superscriptBaselineDropMax, .subSuperscriptGapMin, .superscriptBottomMaxWithSubscript, .spaceAfterScript, .upperLimitGapMin, .upperLimitBaselineRiseMin, .lowerLimitGapMin, .lowerLimitBaselineDropMin, .stackTopShiftUp, .stackTopDisplayStyleShiftUp, .stackBottomShiftDown, .stackBottomDisplayStyleShiftDown, .stackGapMin, .stackDisplayStyleGapMin, .stretchStackTopShiftUp, .stretchStackBottomShiftDown, .stretchStackGapAboveMin, .stretchStackGapBelowMin, .fractionNumeratorShiftUp, .fractionNumeratorDisplayStyleShiftUp, .fractionDenominatorShiftDown, .fractionDenominatorDisplayStyleShiftDown, .fractionNumeratorGapMin, .fractionNumDisplayStyleGapMin, .fractionRuleThickness, .fractionDenominatorGapMin, .fractionDenomDisplayStyleGapMin, .skewedFractionHorizontalGap, .skewedFractionVerticalGap, .overbarVerticalGap, .overbarRuleThickness, .overbarExtraAscender, .underbarVerticalGap, .underbarRuleThickness, .underbarExtraDescender, .radicalVerticalGap, .radicalDisplayStyleVerticalGap, .radicalRuleThickness, .radicalExtraAscender, .radicalKernBeforeDegree, .radicalKernAfterDegree, .radicalDegreeBottomRaisePercent]

/-- The value of a constant at the size and the instance of a setting, and a percentage as it is. Four of them go along the line, and the others up or down.
[`math#mathconstants-table/7`] -/
def MathConstants.value (t : MathConstants) (s : Setting) : Constant → Read Rat
  | .scriptPercentScaleDown => return t.scriptPercentScaleDown
  | .scriptScriptPercentScaleDown => return t.scriptScriptPercentScaleDown
  | .delimitedSubFormulaMinHeight => return t.delimitedSubFormulaMinHeight
  | .displayOperatorMinHeight => return t.displayOperatorMinHeight
  | .mathLeading => t.mathLeading.up s
  | .axisHeight => t.axisHeight.up s
  | .accentBaseHeight => t.accentBaseHeight.up s
  | .flattenedAccentBaseHeight => t.flattenedAccentBaseHeight.up s
  | .subscriptShiftDown => t.subscriptShiftDown.up s
  | .subscriptTopMax => t.subscriptTopMax.up s
  | .subscriptBaselineDropMin => t.subscriptBaselineDropMin.up s
  | .superscriptShiftUp => t.superscriptShiftUp.up s
  | .superscriptShiftUpCramped => t.superscriptShiftUpCramped.up s
  | .superscriptBottomMin => t.superscriptBottomMin.up s
  | .superscriptBaselineDropMax => t.superscriptBaselineDropMax.up s
  | .subSuperscriptGapMin => t.subSuperscriptGapMin.up s
  | .superscriptBottomMaxWithSubscript => t.superscriptBottomMaxWithSubscript.up s
  | .spaceAfterScript => t.spaceAfterScript.across s
  | .upperLimitGapMin => t.upperLimitGapMin.up s
  | .upperLimitBaselineRiseMin => t.upperLimitBaselineRiseMin.up s
  | .lowerLimitGapMin => t.lowerLimitGapMin.up s
  | .lowerLimitBaselineDropMin => t.lowerLimitBaselineDropMin.up s
  | .stackTopShiftUp => t.stackTopShiftUp.up s
  | .stackTopDisplayStyleShiftUp => t.stackTopDisplayStyleShiftUp.up s
  | .stackBottomShiftDown => t.stackBottomShiftDown.up s
  | .stackBottomDisplayStyleShiftDown => t.stackBottomDisplayStyleShiftDown.up s
  | .stackGapMin => t.stackGapMin.up s
  | .stackDisplayStyleGapMin => t.stackDisplayStyleGapMin.up s
  | .stretchStackTopShiftUp => t.stretchStackTopShiftUp.up s
  | .stretchStackBottomShiftDown => t.stretchStackBottomShiftDown.up s
  | .stretchStackGapAboveMin => t.stretchStackGapAboveMin.up s
  | .stretchStackGapBelowMin => t.stretchStackGapBelowMin.up s
  | .fractionNumeratorShiftUp => t.fractionNumeratorShiftUp.up s
  | .fractionNumeratorDisplayStyleShiftUp => t.fractionNumeratorDisplayStyleShiftUp.up s
  | .fractionDenominatorShiftDown => t.fractionDenominatorShiftDown.up s
  | .fractionDenominatorDisplayStyleShiftDown => t.fractionDenominatorDisplayStyleShiftDown.up s
  | .fractionNumeratorGapMin => t.fractionNumeratorGapMin.up s
  | .fractionNumDisplayStyleGapMin => t.fractionNumDisplayStyleGapMin.up s
  | .fractionRuleThickness => t.fractionRuleThickness.up s
  | .fractionDenominatorGapMin => t.fractionDenominatorGapMin.up s
  | .fractionDenomDisplayStyleGapMin => t.fractionDenomDisplayStyleGapMin.up s
  | .skewedFractionHorizontalGap => t.skewedFractionHorizontalGap.across s
  | .skewedFractionVerticalGap => t.skewedFractionVerticalGap.up s
  | .overbarVerticalGap => t.overbarVerticalGap.up s
  | .overbarRuleThickness => t.overbarRuleThickness.up s
  | .overbarExtraAscender => t.overbarExtraAscender.up s
  | .underbarVerticalGap => t.underbarVerticalGap.up s
  | .underbarRuleThickness => t.underbarRuleThickness.up s
  | .underbarExtraDescender => t.underbarExtraDescender.up s
  | .radicalVerticalGap => t.radicalVerticalGap.up s
  | .radicalDisplayStyleVerticalGap => t.radicalDisplayStyleVerticalGap.up s
  | .radicalRuleThickness => t.radicalRuleThickness.up s
  | .radicalExtraAscender => t.radicalExtraAscender.up s
  | .radicalKernBeforeDegree => t.radicalKernBeforeDegree.across s
  | .radicalKernAfterDegree => t.radicalKernAfterDegree.across s
  | .radicalDegreeBottomRaisePercent => return t.radicalDegreeBottomRaisePercent

/-- The constants at the size and the instance of a font, or nothing for a font without them. -/
def Source.values? (m : Source) : Read (Option (Constant → Rat)) := do
  let some t := m.constants? | return none
  let all ← Constant.all.mapM fun c => return (c, ← t.value m.setting c)
  return some fun c => (all.lookup c).getD 0

/-! ## Boxes and styles -/

/-- The ink of a part: how far it reaches above its baseline, and how far below it. -/
structure InkBox where
  height : Rat
  depth : Rat
deriving Repr, DecidableEq, Inhabited

/-- What some constants depend on besides the parts. -/
structure MathStyle where
  /-- A formula that stands by itself, and not in a line of text. -/
  isDisplay : Bool := false
  /-- One under something, such as a root, whose superscripts are lower. -/
  isCramped : Bool := false
deriving Repr, DecidableEq, Inhabited

/-! ## Scripts -/

/-- How large a script is beside its base on a level: 1 for a script, 2 for one of a script, and deeper ones as those of level 2, for which the font has no other number.
[`math/MathConstants table/1,3`] -/
def scriptScale (k : Constant → Rat) (level : Nat) : Rat :=
  if level = 0 then 1 else k (if level = 1 then .scriptPercentScaleDown else .scriptScriptPercentScaleDown) / 100

/-- What is asked of `GSUB` for a glyph of a formula (`math#opentype-layout-tags-used-with-the-math-table`): its form for a script on a level, of which fonts have two (`features_pt#tag-ssty/17`), and
the flat form of an accent. The script is that of mathematics, `Zmth`, whose tag is `math`; a glyph without such a form stays as it is, and only the client scales and moves it
(`math#opentype-layout-tags-used-with-the-math-table/7`).
[`features_ae#tag-dtls/5`, `features_pt#tag-ssty/7-10`, `math#opentype-layout-tags-used-with-the-math-table/3,6,10-12,15,21,22`] -/
def formFeatures (level : Nat) (isFlat : Bool) : List (String × Nat) := [("ssty", min level 2), ("flac", if isFlat then 1 else 0)]

/-- How wide a script is, with the space behind it, or before it where it stands before its base.
[`math/MathConstants table/35`] -/
def scriptWidth (k : Constant → Rat) (advance : Rat) : Rat := advance + k .spaceAfterScript

/-- How far a superscript goes up. `box?` is the base's if that is a box, or a shape that grew.
[`math#extendedshapecoverage-table/4`, `math#mathconstants-table/8,14`, `math/MathConstants table/23,25-27,29,30`] -/
def superscriptShift (k : Constant → Rat) (style : MathStyle) (script : InkBox) (box? : Option InkBox) : Rat :=
  let shift := max (k (if style.isCramped then .superscriptShiftUpCramped else .superscriptShiftUp)) (k .superscriptBottomMin + script.depth)
  match box? with
  | some box => max shift (box.height - k .superscriptBaselineDropMax)
  | none => shift

/-- spec 064 FR18: by its standard shift at least, with its ink no lower than the font wants, and beside a box its baseline no further below the top of that. -/
theorem superscriptShift_le (k : Constant → Rat) (style : MathStyle) (script : InkBox) (box? : Option InkBox) (up : Rat) : superscriptShift k style script box? ≤ up ↔
    k (if style.isCramped then .superscriptShiftUpCramped else .superscriptShiftUp) ≤ up ∧ k .superscriptBottomMin ≤ up - script.depth ∧
      ∀ box ∈ box?, box.height - up ≤ k .superscriptBaselineDropMax := by
  cases box? <;> simp [superscriptShift] <;> grind

/-- How far a subscript goes down.
[`math#mathconstants-table/6,8,14`, `math/MathConstants table/18-20,22-24`] -/
def subscriptShift (k : Constant → Rat) (script : InkBox) (box? : Option InkBox) : Rat :=
  let shift := max (k .subscriptShiftDown) (script.height - k .subscriptTopMax)
  match box? with
  | some box => max shift (box.depth + k .subscriptBaselineDropMin)
  | none => shift

/-- spec 064 FR18: by its standard shift at least, with its ink no higher than the font wants, and beside a box its baseline so far below the bottom of that at least. -/
theorem subscriptShift_le (k : Constant → Rat) (script : InkBox) (box? : Option InkBox) (down : Rat) : subscriptShift k script box? ≤ down ↔
    k .subscriptShiftDown ≤ down ∧ script.height - down ≤ k .subscriptTopMax ∧ ∀ box ∈ box?, k .subscriptBaselineDropMin ≤ down - box.depth := by
  cases box? <;> simp [subscriptShift] <;> grind

/-- The space between the ink of a part that is `up` above a baseline and of one that is `down` below it. -/
def gapOf (upper : InkBox) (up : Rat) (lower : InkBox) (down : Rat) : Rat := (up - upper.depth) - (lower.height - down)

/-- Both scripts of a base, each with its own shift: where too little is between them, the superscript goes up first, until its ink is as high as the font lets it, and then the subscript goes
down for the rest.
[`math#mathkerninfo-table/6`, `math/MathConstants table/31,33`] -/
def scriptShifts (k : Constant → Rat) (superscript subscript : InkBox) (up down : Rat) : Rat × Rat :=
  let lacking := max 0 (k .subSuperscriptGapMin - gapOf superscript up subscript down)
  let more := min lacking (max 0 (k .superscriptBottomMaxWithSubscript - (up - superscript.depth)))
  (up + more, down + (lacking - more))

/-- spec 064 FR18: between both scripts is as much space as the font wants, none goes back, the superscript goes no higher than its greatest height to make space, and the subscript goes down
only when the superscript is there. -/
theorem scriptShifts_spec (k : Constant → Rat) (superscript subscript : InkBox) (up down : Rat) :
    let (up', down') := scriptShifts k superscript subscript up down
    k .subSuperscriptGapMin ≤ gapOf superscript up' subscript down' ∧ up ≤ up' ∧ down ≤ down' ∧ up' - superscript.depth ≤ max (up - superscript.depth) (k .superscriptBottomMaxWithSubscript) ∧
      (down < down' → k .superscriptBottomMaxWithSubscript ≤ up' - superscript.depth) := by
  simp only [scriptShifts, gapOf]
  grind

/-! ## Limits -/

/-- How far a limit above an operator is above the operator's baseline, and one below it below.
[`math/MathConstants table/38,39`] -/
def upperLimitShift (k : Constant → Rat) (operator limit : InkBox) : Rat := operator.height + max (k .upperLimitBaselineRiseMin) (k .upperLimitGapMin + limit.depth)
/-- [`math/MathConstants table/40,41`] -/
def lowerLimitShift (k : Constant → Rat) (operator limit : InkBox) : Rat := operator.depth + max (k .lowerLimitBaselineDropMin) (k .lowerLimitGapMin + limit.height)

/-- spec 064 FR18: between the ink of the operator and of a limit, and from that ink to the baseline of the limit, is as much as the font wants. -/
theorem upperLimitShift_le (k : Constant → Rat) (operator limit : InkBox) (up : Rat) : upperLimitShift k operator limit ≤ up ↔
    k .upperLimitBaselineRiseMin ≤ up - operator.height ∧ k .upperLimitGapMin ≤ (up - limit.depth) - operator.height := by
  simp only [upperLimitShift]
  grind
/-- spec 064 FR18: the same below it. -/
theorem lowerLimitShift_le (k : Constant → Rat) (operator limit : InkBox) (down : Rat) : lowerLimitShift k operator limit ≤ down ↔
    k .lowerLimitBaselineDropMin ≤ down - operator.depth ∧ k .lowerLimitGapMin ≤ (down - limit.height) - operator.depth := by
  simp only [lowerLimitShift]
  grind

/-! ## Stacks and fractions -/

/-- Two parts on top of each other without a rule: each has its shift, and what is missing of the space between them is shared by both, since the page doesn't say which of them moves
(`docs/open-points.md`).
[`math/MathConstants table/42-46,48`] -/
def stackShifts (k : Constant → Rat) (style : MathStyle) (top bottom : InkBox) : Rat × Rat :=
  let up := k (if style.isDisplay then .stackTopDisplayStyleShiftUp else .stackTopShiftUp)
  let down := k (if style.isDisplay then .stackBottomDisplayStyleShiftDown else .stackBottomShiftDown)
  let lacking := max 0 (k (if style.isDisplay then .stackDisplayStyleGapMin else .stackGapMin) - gapOf top up bottom down)
  (up + lacking / 2, down + lacking / 2)

/-- spec 064 FR18: between both parts is as much space as the font wants, and none has less than its standard shift. -/
theorem stackShifts_spec (k : Constant → Rat) (style : MathStyle) (top bottom : InkBox) :
    let (up, down) := stackShifts k style top bottom
    k (if style.isDisplay then .stackDisplayStyleGapMin else .stackGapMin) ≤ gapOf top up bottom down ∧
      k (if style.isDisplay then .stackTopDisplayStyleShiftUp else .stackTopShiftUp) ≤ up ∧
      k (if style.isDisplay then .stackBottomDisplayStyleShiftDown else .stackBottomShiftDown) ≤ down := by
  simp only [stackShifts, gapOf]
  grind

/-- The upper and the lower edge of the rule of a fraction, which stands on the axis.
[`math/MathConstants table/10,13,65`] -/
def fractionRule (k : Constant → Rat) : Rat × Rat := (k .axisHeight + k .fractionRuleThickness / 2, k .axisHeight - k .fractionRuleThickness / 2)

/-- How far the numerator of a fraction goes up, and the denominator down.
[`math/MathConstants table/56,57,62,64`] -/
def numeratorShift (k : Constant → Rat) (style : MathStyle) (numerator : InkBox) : Rat :=
  max (k (if style.isDisplay then .fractionNumeratorDisplayStyleShiftUp else .fractionNumeratorShiftUp))
    ((fractionRule k).1 + k (if style.isDisplay then .fractionNumDisplayStyleGapMin else .fractionNumeratorGapMin) + numerator.depth)
/-- [`math/MathConstants table/19,59,60,66,67`] -/
def denominatorShift (k : Constant → Rat) (style : MathStyle) (denominator : InkBox) : Rat :=
  max (k (if style.isDisplay then .fractionDenominatorDisplayStyleShiftDown else .fractionDenominatorShiftDown))
    (k (if style.isDisplay then .fractionDenomDisplayStyleGapMin else .fractionDenominatorGapMin) + denominator.height - (fractionRule k).2)

/-- spec 064 FR18: by its standard shift at least, and with as much space to the rule as the font wants. -/
theorem numeratorShift_le (k : Constant → Rat) (style : MathStyle) (numerator : InkBox) (up : Rat) : numeratorShift k style numerator ≤ up ↔
    k (if style.isDisplay then .fractionNumeratorDisplayStyleShiftUp else .fractionNumeratorShiftUp) ≤ up ∧
      k (if style.isDisplay then .fractionNumDisplayStyleGapMin else .fractionNumeratorGapMin) ≤ (up - numerator.depth) - (fractionRule k).1 := by
  simp only [numeratorShift]
  grind
/-- spec 064 FR18: the same for what is below the rule. -/
theorem denominatorShift_le (k : Constant → Rat) (style : MathStyle) (denominator : InkBox) (down : Rat) : denominatorShift k style denominator ≤ down ↔
    k (if style.isDisplay then .fractionDenominatorDisplayStyleShiftDown else .fractionDenominatorShiftDown) ≤ down ∧
      k (if style.isDisplay then .fractionDenomDisplayStyleGapMin else .fractionDenominatorGapMin) ≤ (fractionRule k).2 - (denominator.height - down) := by
  simp only [denominatorShift]
  grind

/-- A fraction with a slanted rule: how far its two parts are from each other across, and how far the baseline of the upper one is above that of the lower one, so that their ink is as far
apart as the font wants.
[`math/MathConstants table/68,69`] -/
def skewedFraction (k : Constant → Rat) (top bottom : InkBox) : Rat × Rat := (k .skewedFractionHorizontalGap, bottom.height + k .skewedFractionVerticalGap + top.depth)

/-! ## Something stretched, with words -/

/-- How far something above a part that is stretched goes up, such as the words on an arrow, and something below it down.
[`math/MathConstants table/50,52`] -/
def aboveStretchedShift (k : Constant → Rat) (stretched above : InkBox) : Rat := max (k .stretchStackTopShiftUp) (stretched.height + k .stretchStackGapAboveMin + above.depth)
/-- [`math/MathConstants table/51,54`] -/
def belowStretchedShift (k : Constant → Rat) (stretched below : InkBox) : Rat := max (k .stretchStackBottomShiftDown) (stretched.depth + k .stretchStackGapBelowMin + below.height)

/-- spec 064 FR18: by its standard shift at least, and with as much space to what is stretched as the font wants. -/
theorem aboveStretchedShift_le (k : Constant → Rat) (stretched above : InkBox) (up : Rat) : aboveStretchedShift k stretched above ≤ up ↔
    k .stretchStackTopShiftUp ≤ up ∧ k .stretchStackGapAboveMin ≤ (up - above.depth) - stretched.height := by
  simp only [aboveStretchedShift]
  grind
/-- spec 064 FR18: the same below it. -/
theorem belowStretchedShift_le (k : Constant → Rat) (stretched below : InkBox) (down : Rat) : belowStretchedShift k stretched below ≤ down ↔
    k .stretchStackBottomShiftDown ≤ down ∧ k .stretchStackGapBelowMin ≤ (down - below.height) - stretched.depth := by
  simp only [belowStretchedShift]
  grind

/-! ## Bars and roots -/

/-- A bar over something: how high its lower edge is, its upper one, and the top of all with the space that is kept free. A bar below is the same, downwards, and the one of a root has its own
constants.
[`math/MathConstants table/70-72`] -/
def overbar (k : Constant → Rat) (base : InkBox) : Rat × Rat × Rat := bar base.height (k .overbarVerticalGap) (k .overbarRuleThickness) (k .overbarExtraAscender)
where bar (edge gap rule extra : Rat) : Rat × Rat × Rat := (edge + gap, edge + gap + rule, edge + gap + rule + extra)
/-- [`math/MathConstants table/73-75`] -/
def underbar (k : Constant → Rat) (base : InkBox) : Rat × Rat × Rat := overbar.bar base.depth (k .underbarVerticalGap) (k .underbarRuleThickness) (k .underbarExtraDescender)
/-- [`math/MathConstants table/76,79-81`] -/
def radicalBar (k : Constant → Rat) (style : MathStyle) (radicand : InkBox) : Rat × Rat × Rat :=
  overbar.bar radicand.height (k (if style.isDisplay then .radicalDisplayStyleVerticalGap else .radicalVerticalGap)) (k .radicalRuleThickness) (k .radicalExtraAscender)

/-- How tall the sign of a root has to be at least: from the bottom of what is under it to the top of its bar. -/
def radicalSize (k : Constant → Rat) (style : MathStyle) (radicand : InkBox) : Rat := radicand.depth + (radicalBar k style radicand).2.1

/-- Where the degree of a root stands: how far its baseline is above the bottom of the sign, whose size is given, so that its ink begins at a part of that; and how far to the right the sign
begins, behind the kerning before the degree, the degree and the kerning after it, which is below 0.
[`math/MathConstants table/83,85,87`] -/
def radicalDegree (k : Constant → Rat) (signSize degreeWidth degreeDepth : Rat) : Rat × Rat :=
  (signSize * k .radicalDegreeBottomRaisePercent / 100 + degreeDepth, k .radicalKernBeforeDegree + degreeWidth + k .radicalKernAfterDegree)

/-! ## Accents, operators and lines -/

/-- How far an accent goes up over a base, for what that is higher than the accent was made for.
[`features_fj#tag-flac/5`, `math#opentype-layout-tags-used-with-the-math-table/17`, `math/MathConstants table/14`] -/
def accentRise (k : Constant → Rat) (baseHeight : Rat) : Rat := max 0 (baseHeight - k .accentBaseHeight)

/-- Whether an accent over a base has its flat form, which the feature `flac` has (`math#opentype-layout-tags-used-with-the-math-table`).
[`features_fj#tag-flac/6`, `math#opentype-layout-tags-used-with-the-math-table/18`, `math/MathConstants table/16`] -/
def isFlattened (k : Constant → Rat) (baseHeight : Rat) : Bool := k .flattenedAccentBaseHeight < baseHeight

/-- How tall an operator such as a sum is at least: larger in a formula of its own.
[`math/MathConstants table/7`] -/
def operatorSize (k : Constant → Rat) (style : MathStyle) (own : Rat) : Rat := if style.isDisplay then max own (k .displayOperatorMinHeight) else own

/-- Whether something in parentheses is so tall that it counts as a formula in the formula.
[`math/MathConstants table/5`] -/
def isSubFormula (k : Constant → Rat) (height : Rat) : Bool := k .delimitedSubFormulaMinHeight ≤ height

/-- By how much a line gets higher and deeper for a formula in it, whose ink goes beyond what the line has for it: the ascender with the line gap but for `mathLeading`, and the descender, which
is below 0.
[`math/MathConstants table/8,9`] -/
def lineGrowth (k : Constant → Rat) (typoAscender typoDescender typoLineGap : Rat) (formula : InkBox) : Rat × Rat :=
  (max 0 (formula.height - (typoAscender + typoLineGap - k .mathLeading)), max 0 (formula.depth + typoDescender))

end Fonts.MathTable
