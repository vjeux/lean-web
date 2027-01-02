import Fonts.Math.Constants
import Fonts.Math.Grow
import Fonts.Math.Stretch
import Fonts.Rules.Test
import Fonts.Script.Test

/-!
# Mathematics

Each place of the page `math` that `Fonts.Math` goes by, on fonts with a `MATH` of a few hundred bytes. What a shift is for is a theorem beside each in `Fonts.Math.Constants`, and how long an
assembly is in `Fonts.Math.Grow`; here are the numbers.
-/

namespace Fonts.MathTable.Test

open Fonts.FileTest Fonts.Rules.Test

/-! ## Tables in bytes -/

/-- Parts one behind the other, with the offset of each from a place on, and 0 for one that is not there. -/
def behind (start : Nat) (parts : List (List UInt8)) : List Int × List UInt8 :=
  parts.foldl (init := ([], [])) fun (places, data) part => (places ++ [if part.isEmpty then 0 else ((start + data.length : Nat) : Int)], data ++ part)

def covering (glyphs : List Nat) : List UInt8 := words ([1, (glyphs.length : Int)] ++ glyphs.map Int.ofNat)

/-- Values without corrections. -/
def values (all : List Int) : List UInt8 := words (all.flatMap ([·, 0]))

/-- A table with a value for each of some glyphs. `count` is how many it says that it has. -/
def listed (glyphs : List Nat) (all : List Int) (count : Nat := all.length) : List UInt8 := words [4 + 4 * all.length, count] ++ values all ++ covering glyphs

/-- `MathConstants` with 100 for the first constant, 101 for the second one, and so on. The axis is one pixel higher at 12 pixels per em, and the space behind a script a pixel narrower. -/
def constantsTable : List UInt8 :=
  let (axis, space) : Int × Int := (214, 222)
  words [100, 101, 102, 103] ++ (List.range 51).flatMap (fun (k : Nat) => words [104 + (k : Int), if k = 1 then axis else if k = 13 then space else 0]) ++ words [155] ++ words [12, 12, 1, 0x4000] ++ words [12, 12, 1, 0xC000 - 0x10000]

/-- The kerning of a corner. -/
def kern (heights kerns : List Int) : List UInt8 := words [heights.length] ++ values heights ++ values kerns

/-- `MathKernInfo`: for each glyph its corners at the top right, top left, bottom right and bottom left. -/
def kernInfo (glyphs : List (Nat × List (List UInt8))) (count : Nat := glyphs.length) (hasCoverage : Bool := true) : List UInt8 :=
  let start := 4 + 8 * glyphs.length
  let coverage := covering (glyphs.map (·.1))
  let (places, data) := behind (start + coverage.length) (glyphs.flatMap (·.2))
  words [if hasCoverage then start else 0, count] ++ words places ++ coverage ++ data

/-- `MathGlyphInfo` with its four parts. -/
def glyphInfo (parts : List (List UInt8)) : List UInt8 := let (places, data) := behind 8 parts; words places ++ data

/-- A part of an assembly: its glyph, its two connectors and its advance, and whether it is an extender. -/
def part (glyph first last advance : Nat) (isExtender : Bool := false) : GlyphPart :=
  { glyphID := glyph, startConnectorLength := first, endConnectorLength := last, fullAdvance := advance, partFlags := if isExtender then 1 else 0 }

/-- `MathGlyphConstruction`: variants with their sizes, and parts with the italics correction of all of them. -/
def construction (ready : List (Nat × Nat)) (parts : List GlyphPart := []) (correction : Int := 0) : List UInt8 :=
  let assembly := if parts.isEmpty then [] else words [correction, 0, parts.length] ++
    parts.flatMap fun p => words [p.glyphID, p.startConnectorLength, p.endConnectorLength, p.fullAdvance, p.partFlags]
  words [if parts.isEmpty then 0 else 4 + 4 * ready.length, ready.length] ++ (ready.flatMap fun (glyph, size) => words [glyph, size]) ++ assembly

/-- `MathVariants` for glyphs that grow up and for some that grow along the line. -/
def growing (least : Nat) (up along : List (Nat × List UInt8)) : List UInt8 :=
  let start := 10 + 2 * (up.length + along.length)
  let (places, data) := behind start ([covering (up.map (·.1)), covering (along.map (·.1))] ++ (up ++ along).map (·.2))
  words ([(least : Int)] ++ places.take 2 ++ [(up.length : Int), (along.length : Int)] ++ places.drop 2) ++ data

/-- `MATH` with its three parts. -/
def mathTable (parts : List (List UInt8)) : List UInt8 := let (places, data) := behind 10 parts; words ([1, 0] ++ places) ++ data

/-- What a font with a table says, at a size in pixels per em if there is one. -/
def says {α : Type} (parts : List (List UInt8)) (of : Source → Read α) (ppem? : Option Nat := none) : Option α := (do
  let f ← Font.ofFile (file (plain ++ [("MATH", mathTable parts)]))
  let some m ← source? f #[] ppem? ppem? | throw "no table"
  of m : Read α).toOption

/-! ## Values -/

/-- spec 064 FR18: each constant is the value with its name (`math#mathconstants-table`), in the order of the table. With the corrections of 12 pixels per em the axis is 1000/12 units higher, and
the space behind a script as much narrower; at another size and without one they are as they are (`math#mathvaluerecord`). -/
def constants_of_a_font : Bool :=
  let all (ppem? : Option Nat) := says [constantsTable, [], []] (fun m => return (← m.values?).map fun k => Constant.all.map k) ppem?
  let own : List Rat := (List.range 56).map fun k => ((100 + k : Nat) : Rat)
  Constant.all.length = 56 && Constant.all.eraseDups.length = 56 && all none = some (some own) && all (some 13) = some (some own) &&
  all (some 12) = some (some (own.map fun x => if x = 105 then 105 + 1000 / 12 else if x = 117 then 117 - 1000 / 12 else x)) &&
  (says [[], [], []] (·.values?)).any Option.isNone

#guard constants_of_a_font

/-- spec 064 FR18: the constants by their names: some from each end of the table. -/
def names_of_constants : Bool :=
  says [constantsTable, [], []] (fun m => return (← m.values?).map fun k =>
    [Constant.scriptPercentScaleDown, .displayOperatorMinHeight, .mathLeading, .axisHeight, .superscriptShiftUp, .spaceAfterScript, .fractionRuleThickness, .radicalKernAfterDegree, .radicalDegreeBottomRaisePercent].map k) =
    some (some [100, 103, 104, 105, 111, 117, 138, 154, 155])

#guard names_of_constants

/-- spec 064 FR18: the italics correction and the place for an accent of a glyph: 0 and the middle of its advance for one that the font has not, and for one behind the end of the list, or without
the tables (`math#mathitalicscorrectioninfo-table`, `math#mathtopaccentattachment-table`); which glyphs are shapes that grew (`math#extendedshapecoverage-table`). -/
def values_of_glyphs : Bool :=
  let info := glyphInfo [listed [1, 2] [30, -7], listed [0, 1, 2] [250, 260, 270] (count := 2), covering [2], []]
  (List.range 4).map (fun g => says [[], info, []] (·.italicsCorrection g)) = [some 0, some 30, some (-7), some 0] &&
  (List.range 4).map (fun g => says [[], info, []] (·.topAccent g 600)) = [some 250, some 260, some 300, some 300] &&
  (List.range 4).map (fun g => says [[], info, []] (·.isExtended g)) = [some false, some false, some true, some false] &&
  [[], glyphInfo [[], [], [], []]].all fun info => says [[], info, []] (fun m => return (← m.italicsCorrection 1, ← m.topAccent 1 600, ← m.isExtended 1, ← m.kernAt 1 .topLeft 0)) = some (0, 300, false, 0)

#guard values_of_glyphs

/-- spec 064 FR18: what the corrections are for: a run of slanted glyphs before something upright, the limits of an integral, and an accent over its base. -/
def uses_of_corrections : Bool :=
  runWidth 500 40 true = 540 && runWidth 500 40 false = 500 && limitMoves 40 = (20, -20) && accentMove 260 200 = 60

#guard uses_of_corrections

/-! ## Kerning -/

/-- spec 064 FR18: a value holds from its height on to before the next one (`math#mathkerninfo-table`): below the first height the first one counts, and from the last one on the last. -/
def kerning_at_heights : Bool :=
  let info := glyphInfo [[], [], [], kernInfo [(1, [kern [-100, 0, 300] [1, 2, 3, 4], [], kern [] [9], kern [50] [-5, 5]])]]
  let at_ (glyph : Nat) (corner : Corner) (heights : List Rat) := heights.map fun h => says [[], info, []] (·.kernAt glyph corner h)
  at_ 1 .topRight [-101, -100, -1, 0, 299, 300, 1000] = [1, 2, 2, 3, 3, 4, 4].map some && at_ 1 .bottomRight [-1000, 0, 1000] = [9, 9, 9].map some && at_ 1 .bottomLeft [49, 50] = [-5, 5].map some &&
  at_ 1 .topLeft [0] = [some 0] && at_ 2 .topRight [0] = [some 0] &&
  -- a glyph behind the end of the records, and a table without a coverage
  (let two := [(1, [kern [] [9], [], [], []]), (2, [kern [] [8], [], [], []])]
   [1, 2].map (fun g => says [[], glyphInfo [[], [], [], kernInfo two (count := 1)], []] (·.kernAt g .topRight 0)) = [some 9, some 0] &&
   says [[], glyphInfo [[], [], [], kernInfo two (hasCoverage := false)], []] (·.kernAt 1 .topRight 0) = some 0)

#guard kerning_at_heights

/-- spec 064 FR18: the kerning of scripts by the steps of the page (`math#mathkerninfo-table`): glyph 1 is the base, and glyph 2 the script, 400 up or 200 down. The superscript's box begins
100 above its baseline, at 500, and the base's ends at 700: the sums of the two corners are 10 + 1 and 20 + 0 there. The subscript's box ends at 150 and the base's at -20. -/
def kerning_of_scripts : Bool :=
  let info := glyphInfo [[], [], [], kernInfo [(1, [kern [600] [10, 20], [], kern [0] [-3, 8], []]), (2, [[], kern [200] [-4, 6], [], kern [250] [1, 0]])]]
  let (up, down) := (fun (bottom top : Rat) => says [[], info, []] (·.superscriptKern 1 2 400 bottom top), fun (top bottom : Rat) => says [[], info, []] (·.subscriptKern 1 2 200 top bottom))
  up 100 700 = some 11 && up 250 700 = some 20 && up 100 550 = some 11 && up 300 600 = some 20 &&
  -- at 150 the base has 8 and the script at 350 has 6; at -20 these are -3 and, at 180, -4
  down 350 (-20) = some (-7) && down 350 0 = some 14 && down 150 300 = some (-7) &&
  scriptPlaces 500 30 11 (-7) = (541, 493)

#guard kerning_of_scripts

/-! ## Glyphs that grow -/

/-- spec 064 FR18: the first variant that is large enough, or else an assembly, or the largest variant of a font without one (`math#mathglyphconstruction-table`), in each direction by its own list. -/
def variants_of_glyphs : Bool :=
  let brace := [part 4 0 100 300, part 5 100 100 200 true, part 6 100 0 300]
  let table := growing 20 [(0, construction [(0, 500), (2, 800)]), (1, construction [(1, 400), (2, 600)] brace 7)] [(0, construction [(9, 1)]), (2, construction [(9, 900), (8, 1200), (7, 1000), (6, 1200)])]
  let of (isVertical : Bool) (glyph : Nat) (size : Rat) := says [[], [], table] fun m => m.variants?.mapM fun t => t.grow m.setting isVertical glyph size
  [500, 501, 800, 801].map (of true 0) = [0, 2, 2, 2].map (fun g => some (some (.glyph g))) && [400, 401, 600].map (of true 1) = [1, 2, 2].map (fun g => some (some (.glyph g))) &&
  of true 1 700 = some (some (.parts [⟨4, 0, 300⟩, ⟨5, 250, 200⟩, ⟨6, 400, 300⟩] 7)) &&
  [900, 901, 1300].map (of false 2) = [9, 8, 8].map (fun g => some (some (.glyph g))) && of false 0 5 = some (some (.glyph 9)) && of false 1 5000 = some (some (.glyph 1)) && of true 2 5000 = some (some (.glyph 2)) &&
  says [[], [], []] (fun m => return m.variants?.isNone) = some true

#guard variants_of_glyphs

/-- spec 064 FR18: assemblies of a brace by the three steps of the page (`math#glyphassembly-table`): without the extender it is 500 to 580 long, with it once 600 to 760, and twice 700 to 940. A
size below what a count can have gives its shortest, and the offsets are those of the overlaps that are left. -/
def sizes_of_assemblies : Bool :=
  let brace := [part 4 0 100 300, part 5 100 100 200 true, part 6 100 0 300]
  let of (size : Rat) := let placed := assemble 20 brace size; (placed.map fun p => (p.glyph, p.offset), sizeOf placed)
  of 0 = ([(4, 0), (6, 200)], 500) && of 550 = ([(4, 0), (6, 250)], 550) && of 580 = ([(4, 0), (6, 280)], 580) && of 581 = ([(4, 0), (5, 200), (6, 300)], 600) && of 700 = ([(4, 0), (5, 250), (6, 400)], 700) &&
  of 760 = ([(4, 0), (5, 280), (6, 460)], 760) && of 761 = ([(4, 0), (5, 200 + 61 / 3), (5, 300 + 122 / 3), (6, 461)], 761) &&
  -- without an extender: as long as the two parts can be; and no more extenders than the limit
  sizeOf (assemble 20 [part 4 0 100 300, part 6 100 0 300] 9999) = 580 && sizeOf (assemble 20 brace 9999 (most := 3)) = 1120 && assemble 20 [] 100 = [] &&
  (assemble 20 [part 5 100 100 200 true] 1).length = 1 && assemble 20 [part 5 100 100 200 true] 0 = []

#guard sizes_of_assemblies

/-- spec 064 FR18: connections that have different connectors (`math#glyphassembly-table/13`): each gets longer by the same amount, and one that has no more to give leaves the rest to the others; the
shorter of two connectors that meet counts, and all of one that is shorter than the least overlap. -/
def connections_of_parts : Bool :=
  let parts := [part 1 0 30 300, part 2 100 100 300, part 3 120 10 300, part 4 50 0 300]
  joints 20 parts = [⟨30, 10⟩, ⟨100, 80⟩, ⟨10, 0⟩] && shortest 20 parts = 1060 && longest 20 parts = 1150 &&
  (joined 20 parts 1060).map (·.offset) = [0, 270, 470, 760] && (joined 20 parts 1070).map (·.offset) = [0, 275, 480, 770] && (joined 20 parts 1110).map (·.offset) = [0, 280, 520, 810] &&
  (joined 20 parts 2000).map (·.offset) = [0, 280, 560, 850] && level [0, 10, 80] 50 = 40 && level [] 3 = 0

#guard connections_of_parts

/-- spec 064 FR18: the assemblies of web pages (MathML Core, 5.3.1), of the same brace: one overlap for all connections, which is no more than any connector has, so that an assembly can be longer than what
is asked for. The ends of the first and of the last part, which meet nothing, don't count (`docs/spec-issues/mathml-core-connectors.md`). -/
def assemblies_of_pages : Bool :=
  let brace := [part 4 0 100 300, part 5 100 100 200 true, part 6 100 0 300]
  let of (size : Rat) := (stretched 20 brace size).map fun p => (p.glyph, p.offset)
  of 400 = [(4, 0), (6, 200)] && of 500 = [(4, 0), (6, 200)] && of 580 = [(4, 0), (6, 280)] && of 581 = [(4, 0), (5, 200), (6, 300)] && of 700 = [(4, 0), (5, 250), (6, 400)] &&
  of 761 = [(4, 0), (5, 661 / 3), (5, 1022 / 3), (6, 461)] && connectors brace = [100, 100, 100, 100] && growth 20 brace = 180 &&
  -- what makes an assembly useless: no extender, one that doesn't make it longer, and a connector that is too short where parts meet
  isValid 20 brace && isValid 100 brace && !isValid 101 brace && !isValid 20 [part 4 0 100 300, part 6 100 0 300] && !isValid 20 [part 5 20 20 20 true] && isValid 20 [part 5 20 20 21 true] &&
  connectors [part 4 1 2 300, part 5 3 4 200] = [3, 2] && connectors [part 5 3 4 200 true] = [3, 4] && connectors [part 5 5 6 1 true, part 4 1 2 300, part 5 3 4 200 true] = [5, 1, 3, 6, 2, 4] &&
  -- extenders alone: none of them for a size below the overlap, and one is as long as it is
  stretched 20 [part 5 100 100 200 true] 10 = [] && (stretched 20 [part 5 100 100 200 true] 150).map (·.offset) = [0]

#guard assemblies_of_pages

/-- spec 064 FR18: what a glyph of a web page becomes (MathML Core, 5.3.2): itself where it is large enough, a variant, an assembly if that is valid, or the last variant; and how wide it can become
when it is stretched upwards. A glyph for which the font has nothing is not stretched. -/
def glyphs_of_pages : Bool :=
  let brace := [part 4 0 100 300, part 5 100 100 200 true, part 6 100 0 300]
  let table := growing 20 [(0, construction [(3, 500)] [part 4 0 100 300, part 6 100 0 300] 9), (1, construction [(1, 400), (2, 600)] brace 7), (4, construction [])] [(2, construction [(9, 900), (8, 800)])]
  let of (isVertical : Bool) (glyph : Nat) (own size : Rat) := says [[], [], table] (·.stretch isVertical glyph own size)
  of true 1 400 400 = some (some (.glyph 1)) && of true 1 400 401 = some (some (.glyph 2)) && of true 1 400 700 = some (some (.parts [⟨4, 0, 300⟩, ⟨5, 250, 200⟩, ⟨6, 400, 300⟩] 7)) &&
  of true 0 300 900 = some (some (.glyph 3)) && of true 4 300 900 = some (some (.glyph 4)) && of false 2 300 850 = some (some (.glyph 9)) && of false 2 300 900 = some (some (.glyph 9)) && of false 2 900 900 = some (some (.glyph 2)) && of false 2 300 950 = some (some (.glyph 8)) && of true 2 300 900 = some none &&
  (says [[], [], []] (·.stretch true 1 0 100)) = some none &&
  [0, 1, 2, 4].map (fun glyph => says [[], [], table] (·.stretchedWidth glyph fun g => return 100 * (g : Rat) + 50)) = [some 350, some 650, some 250, some 450] &&
  says [[], [], []] (·.stretchedWidth 3 fun _ => return 7) = some 7

#guard glyphs_of_pages

/-! ## Formulas -/

/-- spec 064 FR18: the numbers of some formulas with the constants of Cambria Math's kind, in a font of 1000 units: each is by hand from what the page says of the constant. -/
def parts_of_formulas : Bool :=
  let k : Constant → Rat := fun
    | .scriptPercentScaleDown => 80 | .scriptScriptPercentScaleDown => 60 | .delimitedSubFormulaMinHeight => 1500 | .displayOperatorMinHeight => 1200 | .mathLeading => 150 | .axisHeight => 250
    | .accentBaseHeight => 450 | .flattenedAccentBaseHeight => 650 | .subscriptShiftDown => 200 | .subscriptTopMax => 350 | .subscriptBaselineDropMin => 60 | .superscriptShiftUp => 360
    | .superscriptShiftUpCramped => 290 | .superscriptBottomMin => 120 | .superscriptBaselineDropMax => 230 | .subSuperscriptGapMin => 160 | .superscriptBottomMaxWithSubscript => 350 | .spaceAfterScript => 40
    | .upperLimitGapMin => 100 | .upperLimitBaselineRiseMin => 110 | .lowerLimitGapMin => 170 | .lowerLimitBaselineDropMin => 600 | .stackTopShiftUp => 450 | .stackTopDisplayStyleShiftUp => 580
    | .stackBottomShiftDown => 480 | .stackBottomDisplayStyleShiftDown => 690 | .stackGapMin => 200 | .stackDisplayStyleGapMin => 470 | .stretchStackTopShiftUp => 110 | .stretchStackBottomShiftDown => 600
    | .stretchStackGapAboveMin => 90 | .stretchStackGapBelowMin => 170 | .fractionNumeratorShiftUp => 450 | .fractionNumeratorDisplayStyleShiftUp => 580 | .fractionDenominatorShiftDown => 480
    | .fractionDenominatorDisplayStyleShiftDown => 690 | .fractionNumeratorGapMin => 60 | .fractionNumDisplayStyleGapMin => 200 | .fractionRuleThickness => 60 | .fractionDenominatorGapMin => 70
    | .fractionDenomDisplayStyleGapMin => 210 | .skewedFractionHorizontalGap => 350 | .skewedFractionVerticalGap => 90 | .overbarVerticalGap => 200 | .overbarRuleThickness => 61 | .overbarExtraAscender => 62
    | .underbarVerticalGap => 201 | .underbarRuleThickness => 63 | .underbarExtraDescender => 64 | .radicalVerticalGap => 80 | .radicalDisplayStyleVerticalGap => 180 | .radicalRuleThickness => 65
    | .radicalExtraAscender => 66 | .radicalKernBeforeDegree => 270 | .radicalKernAfterDegree => -550 | .radicalDegreeBottomRaisePercent => 60
  let (text, cramped, display) : MathStyle × MathStyle × MathStyle := ({}, { isCramped := true }, { isDisplay := true })
  (List.range 4).map (scriptScale k) = [1, 4 / 5, 3 / 5, 3 / 5] && scriptWidth k 300 = 340 &&
  -- x², x² in a root, one that hangs deep, and one beside a tall parenthesis
  superscriptShift k text ⟨500, 0⟩ none = 360 && superscriptShift k cramped ⟨500, 0⟩ none = 290 && superscriptShift k text ⟨500, 300⟩ none = 420 && superscriptShift k text ⟨500, 0⟩ (some ⟨1400, 500⟩) = 1170 &&
  subscriptShift k ⟨400, 0⟩ none = 200 && subscriptShift k ⟨700, 0⟩ none = 350 && subscriptShift k ⟨400, 0⟩ (some ⟨1400, 500⟩) = 560 &&
  -- enough space; 100 is missing and the superscript gives it; 300 is missing, of which it gives 50
  scriptShifts k ⟨500, 0⟩ ⟨300, 0⟩ 360 200 = (360, 200) && scriptShifts k ⟨500, 110⟩ ⟨300, 0⟩ 360 200 = (370, 200) && scriptShifts k ⟨500, 60⟩ ⟨640, 0⟩ 360 200 = (410, 450) &&
  upperLimitShift k ⟨800, 200⟩ ⟨500, 0⟩ = 910 && upperLimitShift k ⟨800, 200⟩ ⟨500, 50⟩ = 950 && lowerLimitShift k ⟨800, 200⟩ ⟨500, 0⟩ = 870 && lowerLimitShift k ⟨800, 200⟩ ⟨400, 0⟩ = 800 &&
  stackShifts k text ⟨500, 0⟩ ⟨500, 0⟩ = (450, 480) && stackShifts k text ⟨500, 200⟩ ⟨700, 0⟩ = (535, 565) && stackShifts k display ⟨500, 200⟩ ⟨700, 0⟩ = (630, 740) &&
  fractionRule k = (280, 220) && numeratorShift k text ⟨500, 0⟩ = 450 && numeratorShift k text ⟨500, 200⟩ = 540 && numeratorShift k display ⟨500, 200⟩ = 680 && numeratorShift k display ⟨500, 0⟩ = 580 &&
  denominatorShift k text ⟨500, 0⟩ = 480 && denominatorShift k text ⟨700, 0⟩ = 550 && denominatorShift k display ⟨700, 0⟩ = 690 && denominatorShift k display ⟨900, 0⟩ = 890 &&
  skewedFraction k ⟨500, 20⟩ ⟨700, 0⟩ = (350, 810) && aboveStretchedShift k ⟨20, 0⟩ ⟨500, 0⟩ = 110 && aboveStretchedShift k ⟨20, 0⟩ ⟨500, 200⟩ = 310 && belowStretchedShift k ⟨0, 10⟩ ⟨300, 0⟩ = 600 &&
  belowStretchedShift k ⟨0, 10⟩ ⟨500, 0⟩ = 680 && overbar k ⟨500, 200⟩ = (700, 761, 823) && underbar k ⟨500, 200⟩ = (401, 464, 528) && radicalBar k text ⟨500, 200⟩ = (580, 645, 711) &&
  radicalBar k display ⟨500, 200⟩ = (680, 745, 811) && radicalSize k text ⟨500, 200⟩ = 845 && radicalDegree k 1000 400 30 = (630, 120) && [400, 450, 700].map (accentRise k) = [0, 0, 250] &&
  [650, 651].map (isFlattened k) = [false, true] && operatorSize k text 900 = 900 && operatorSize k display 900 = 1200 && operatorSize k display 1300 = 1300 && [1499, 1500].map (isSubFormula k) = [false, true] &&
  lineGrowth k 800 (-200) 200 ⟨850, 200⟩ = (0, 0) && lineGrowth k 800 (-200) 200 ⟨900, 250⟩ = (50, 50)

#guard parts_of_formulas

/-! ## Features (`math#opentype-layout-tags-used-with-the-math-table`) -/

/-- spec 064 FR18, FR6: with the script of mathematics, whose tag is `math`, `ssty` gives the first form of a letter for a script and the second one for a script of a script, `flac` a flat accent,
and neither is on by itself; a letter without forms stays (`features_pt#tag-ssty/17`). -/
def features_of_formulas : Bool :=
  let alternates : List UInt8 := words [3, 0, 1, 8] ++ words [1, 14, 1, 8, 2, 4, 5] ++ words [1, 1, 1]
  let flat := Script.Test.Rule.lookup { tag := "flac", «from» := [3], to := [6] }
  let count : Nat := 7
  let data := fontFile 0x00010000 [("GSUB", Script.Test.layoutTable "math" [("flac", flat), ("ssty", alternates)]), ("cmap", Script.Test.cmap [0x61, 0x62, 0x302]), ("head", headTable 1000 100), ("hhea", metricsHeader count),
    ("hmtx", words ((List.range count).flatMap fun (k : Nat) => [(k : Int), 0])), ("maxp", words [0, 0x5000, (count : Int)])]
  let of (features : List (String × Nat)) := Script.Test.shaped data { script := "Zmth", features } [0x61, 0x62, 0x302]
  formFeatures 1 true = [("ssty", 1), ("flac", 1)] && of [] = some [1, 2, 3] && of (formFeatures 1 false) = some [4, 2, 3] && of (formFeatures 2 false) = some [5, 2, 3] && of (formFeatures 3 true) = some [5, 2, 6] && of (formFeatures 0 true) = some [1, 2, 6]

#guard features_of_formulas

end Fonts.MathTable.Test
