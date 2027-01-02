-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Common
import Fonts.Table.Device
import Fonts.Gen.Numbers

/-!
# `MATH`: how formulas are set

How the table is stored (the page `math` of the OpenType specification). What each value is for is in the standard's table.
-/

namespace Fonts.MathTable

/-- A value, with corrections for sizes or instances. `table` is the table that the record is in. -/
record MathValueRecord (table : Bytes) in "math" "MathValueRecord" where
  value : FWORD
  deviceOffset : Offset16 → Common.DeviceTable from table

/-- The values that are the same for all of a formula: gaps, shifts, sizes and thicknesses. -/
record MathConstants in "math" "MathConstants table" where
  scriptPercentScaleDown : int16
  scriptScriptPercentScaleDown : int16
  delimitedSubFormulaMinHeight : UFWORD
  displayOperatorMinHeight : UFWORD
  mathLeading : MathValueRecord(here)
  axisHeight : MathValueRecord(here)
  accentBaseHeight : MathValueRecord(here)
  flattenedAccentBaseHeight : MathValueRecord(here)
  subscriptShiftDown : MathValueRecord(here)
  subscriptTopMax : MathValueRecord(here)
  subscriptBaselineDropMin : MathValueRecord(here)
  superscriptShiftUp : MathValueRecord(here)
  superscriptShiftUpCramped : MathValueRecord(here)
  superscriptBottomMin : MathValueRecord(here)
  superscriptBaselineDropMax : MathValueRecord(here)
  subSuperscriptGapMin : MathValueRecord(here)
  superscriptBottomMaxWithSubscript : MathValueRecord(here)
  spaceAfterScript : MathValueRecord(here)
  upperLimitGapMin : MathValueRecord(here)
  upperLimitBaselineRiseMin : MathValueRecord(here)
  lowerLimitGapMin : MathValueRecord(here)
  lowerLimitBaselineDropMin : MathValueRecord(here)
  stackTopShiftUp : MathValueRecord(here)
  stackTopDisplayStyleShiftUp : MathValueRecord(here)
  stackBottomShiftDown : MathValueRecord(here)
  stackBottomDisplayStyleShiftDown : MathValueRecord(here)
  stackGapMin : MathValueRecord(here)
  stackDisplayStyleGapMin : MathValueRecord(here)
  stretchStackTopShiftUp : MathValueRecord(here)
  stretchStackBottomShiftDown : MathValueRecord(here)
  stretchStackGapAboveMin : MathValueRecord(here)
  stretchStackGapBelowMin : MathValueRecord(here)
  fractionNumeratorShiftUp : MathValueRecord(here)
  fractionNumeratorDisplayStyleShiftUp : MathValueRecord(here)
  fractionDenominatorShiftDown : MathValueRecord(here)
  fractionDenominatorDisplayStyleShiftDown : MathValueRecord(here)
  fractionNumeratorGapMin : MathValueRecord(here)
  fractionNumDisplayStyleGapMin : MathValueRecord(here)
  fractionRuleThickness : MathValueRecord(here)
  fractionDenominatorGapMin : MathValueRecord(here)
  fractionDenomDisplayStyleGapMin : MathValueRecord(here)
  skewedFractionHorizontalGap : MathValueRecord(here)
  skewedFractionVerticalGap : MathValueRecord(here)
  overbarVerticalGap : MathValueRecord(here)
  overbarRuleThickness : MathValueRecord(here)
  overbarExtraAscender : MathValueRecord(here)
  underbarVerticalGap : MathValueRecord(here)
  underbarRuleThickness : MathValueRecord(here)
  underbarExtraDescender : MathValueRecord(here)
  radicalVerticalGap : MathValueRecord(here)
  radicalDisplayStyleVerticalGap : MathValueRecord(here)
  radicalRuleThickness : MathValueRecord(here)
  radicalExtraAscender : MathValueRecord(here)
  radicalKernBeforeDegree : MathValueRecord(here)
  radicalKernAfterDegree : MathValueRecord(here)
  radicalDegreeBottomRaisePercent : int16

/-- By how much a glyph that leans reaches beyond its advance. There is one for each covered glyph (`math/MathItalicsCorrectionInfo
table/3`). -/
record MathItalicsCorrectionInfo in "math" "MathItalicsCorrectionInfo table" where
  italicsCorrectionCoverageOffset : Offset16 → Common.Coverage
  italicsCorrectionCount : uint16
  italicsCorrection : MathValueRecord(here)[italicsCorrectionCount]

/-- Where the middle of an accent is put above a glyph, for each glyph that the coverage table has (`math/MathTopAccentAttachment table/3`).
-/
record MathTopAccentAttachment in "math" "MathTopAccentAttachment table" where
  topAccentCoverageOffset : Offset16 → Common.Coverage
  topAccentAttachmentCount : uint16
  topAccentAttachment : MathValueRecord(here)[topAccentAttachmentCount]

/-- How a script is moved towards a glyph at a height. At a height from `correctionHeight[k - 1]` on and below `correctionHeight[k]` it is
`kernValues[k]`, which goes on below the first height and above the last one. -/
record MathKern in "math" "MathKern table" where
  heightCount : uint16
  correctionHeight : MathValueRecord(here)[heightCount]
  kernValues : MathValueRecord(here)[heightCount + 1]

/-- The kerning at the four corners of a glyph. -/
record MathKernInfoRecord (table : Bytes) in "math" "MathKernInfoRecord" where
  topRightMathKernOffset : Offset16 → MathKern from table
  topLeftMathKernOffset : Offset16 → MathKern from table
  bottomRightMathKernOffset : Offset16 → MathKern from table
  bottomLeftMathKernOffset : Offset16 → MathKern from table

/-- The kerning of the glyphs of a set, one record for each that the coverage table has (`math/MathKernInfo table/3`). -/
record MathKernInfo in "math" "MathKernInfo table" where
  mathKernCoverageOffset : Offset16 → Common.Coverage
  mathKernCount : uint16
  mathKernInfoRecords : MathKernInfoRecord(here)[mathKernCount]

/-- What single glyphs need. What is beside an extended shape goes by the box of its ink, and not by the constants (`math/MathGlyphInfo
table/4`). -/
record MathGlyphInfo in "math" "MathGlyphInfo table" where
  mathItalicsCorrectionInfoOffset : Offset16 → MathItalicsCorrectionInfo
  mathTopAccentAttachmentOffset : Offset16 → MathTopAccentAttachment
  extendedShapeCoverageOffset : Offset16 → Common.Coverage
  mathKernInfoOffset : Offset16 → MathKernInfo

/-- A part of a glyph that is put together, from the start to the end. -/
record GlyphPart in "math" "GlyphPart record" where
  glyphID : uint16
  startConnectorLength : UFWORD
  endConnectorLength : UFWORD
  fullAdvance : UFWORD
  partFlags : uint16

/-- The parts that make a glyph of any size. Its italics correction is one for all sizes (`math/GlyphAssembly table/2`). -/
record GlyphAssembly in "math" "GlyphAssembly table" where
  italicsCorrection : MathValueRecord(here)
  partCount : uint16
  partRecords : GlyphPart[partCount]

/-- A glyph of another size. -/
record MathGlyphVariantRecord in "math" "MathGlyphVariantRecord" where
  variantGlyph : uint16
  advanceMeasurement : UFWORD

/-- The larger forms of a glyph, and how the largest ones are put together. -/
record MathGlyphConstruction in "math" "MathGlyphConstruction table" where
  glyphAssemblyOffset : Offset16 → GlyphAssembly
  variantCount : uint16
  mathGlyphVariantRecords : MathGlyphVariantRecord[variantCount]

/-- The larger forms of glyphs, in both directions. Each count is the number of glyphs that the coverage table of its direction has
(`math/MathVariants table/4,6`). -/
record MathVariants in "math" "MathVariants table" where
  minConnectorOverlap : UFWORD
  vertGlyphCoverageOffset : Offset16 → Common.Coverage
  horizGlyphCoverageOffset : Offset16 → Common.Coverage
  vertGlyphCount : uint16
  horizGlyphCount : uint16
  vertGlyphConstructionOffsets : Offset16[vertGlyphCount] → MathGlyphConstruction
  horizGlyphConstructionOffsets : Offset16[horizGlyphCount] → MathGlyphConstruction

/-- The start of the table. -/
record Header in "math" "MATH Header" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  mathConstantsOffset : Offset16 → MathConstants
  mathGlyphInfoOffset : Offset16 → MathGlyphInfo
  mathVariantsOffset : Offset16 → MathVariants

end Fonts.MathTable
