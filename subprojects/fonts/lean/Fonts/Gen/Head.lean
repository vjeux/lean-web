-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# The headers of a font, and the metrics of its glyphs

`head`, `maxp`, `hhea` with `hmtx`, and `vhea` with `vmtx` and `VORG`, as they are stored. `Fonts.Table.Head` reads them of a
font.
-/

namespace Fonts

/-- The font header. What it asks of fonts, none of which changes how it is read: `checksumAdjustment` counts for nothing in a collection
(`head/table/5`), and nothing here uses it. Of the bits of `flags`, 3 is for fonts with instructions, 5 to 10 and, with embedded bitmaps, 13
are better left at 0 (`head/table/8,10,13`), and `unitsPerEm` is best a power of 2 with TrueType outlines (`head/table/18`). -/
record Head in "head" "" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  fontRevision : Fixed
  checksumAdjustment : uint32
  magicNumber : uint32
  flags : uint16
  /-- The size of the em in font design units, from 16 to 16384. -/
  unitsPerEm : uint16
  created : LONGDATETIME
  modified : LONGDATETIME
  xMin : int16
  yMin : int16
  xMax : int16
  yMax : int16
  macStyle : uint16
  lowestRecPPEM : uint16
  fontDirectionHint : int16
  /-- 0 for short offsets in `loca`, 1 for long ones. -/
  indexToLocFormat : int16
  glyphDataFormat : int16

/-- What both versions of `maxp` begin with. Version 0.5 is that of a font without TrueType outlines, and ends here. -/
record MaxpBase where
  version : Version16Dot16 known 0, 1
  numGlyphs : uint16

/-- The maximum profile of a font with TrueType outlines: what version 1.0 has behind the number of glyphs. `maxZones` is 1 or 2, by whether
instructions use the twilight zone, and 2 is what most fonts are to have (`maxp/Version 1.0/7`). -/
record MaxpTrueType where
  maxPoints : uint16
  maxContours : uint16
  maxCompositePoints : uint16
  maxCompositeContours : uint16
  /-- 1 if instructions do not use the twilight zone, 2 if they do. -/
  maxZones : uint16
  maxTwilightPoints : uint16
  maxStorage : uint16
  maxFunctionDefs : uint16
  maxInstructionDefs : uint16
  maxStackElements : uint16
  maxSizeOfInstructions : uint16
  maxComponentElements : uint16
  maxComponentDepth : uint16

/-- The horizontal header. Its two smallest side bearings are those of the glyphs that have an outline (`hhea/table/7,8`), and nothing here
takes them for the bearings of a glyph. -/
record Hhea in "hhea" "" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  ascender : FWORD
  descender : FWORD
  lineGap : FWORD
  advanceWidthMax : UFWORD
  minLeftSideBearing : FWORD
  minRightSideBearing : FWORD
  xMaxExtent : FWORD
  caretSlopeRise : int16
  caretSlopeRun : int16
  caretOffset : int16
  reserved₁ "(reserved)" : int16
  reserved₂ "(reserved)" : int16
  reserved₃ "(reserved)" : int16
  reserved₄ "(reserved)" : int16
  metricDataFormat : int16
  numberOfHMetrics : uint16

/-- The advance width and the left side bearing of a glyph. -/
record LongHorMetric in "hmtx" "LongHorMetric Record" where
  advanceWidth : UFWORD
  lsb : FWORD

/-- The horizontal metrics. The last advance width holds for every glyph after it too. -/
record Hmtx (numGlyphs numberOfHMetrics : Nat) in "hmtx" "Horizontal Metrics Table" where
  hMetrics : LongHorMetric[numberOfHMetrics]
  leftSideBearings : FWORD[numGlyphs - numberOfHMetrics]

/-- The vertical header, version 1.0. `advanceHeightMax`, the two smallest side bearings and `yMaxExtent` follow from the glyphs
(`vhea/VheaHeader, version 1.0/5`, `vhea/VheaHeader, version 1.1/12`), so a font can have them wrong. Nothing here uses them. -/
record Vhea10 in "vhea" "VheaHeader, version 1.0" where
  version : Version16Dot16 known 1
  ascent : FWORD
  descent : FWORD
  lineGap : FWORD
  advanceHeightMax : UFWORD
  minTopSideBearing : FWORD
  minBottomSideBearing : FWORD
  yMaxExtent : FWORD
  caretSlopeRise : int16
  caretSlopeRun : int16
  caretOffset : int16
  reserved₁ "reserved" : int16
  reserved₂ "reserved" : int16
  reserved₃ "reserved" : int16
  reserved₄ "reserved" : int16
  metricDataFormat : int16
  numOfLongVerMetrics : uint16

/-- The vertical header, version 1.1: version 1.0 with other names and meanings for three fields. -/
record Vhea in "vhea" "VheaHeader, version 1.1" where
  version : Version16Dot16 known 1
  vertTypoAscender : FWORD
  vertTypoDescender : FWORD
  vertTypoLineGap : FWORD
  advanceHeightMax : UFWORD
  minTopSideBearing : FWORD
  minBottomSideBearing : FWORD
  yMaxExtent : FWORD
  caretSlopeRise : int16
  caretSlopeRun : int16
  caretOffset : int16
  reserved₁ "reserved" : int16
  reserved₂ "reserved" : int16
  reserved₃ "reserved" : int16
  reserved₄ "reserved" : int16
  metricDataFormat : int16
  numOfLongVerMetrics : uint16

/-- The advance height and the top side bearing of a glyph. -/
record LongVerMetric in "vmtx" "Table formats" where
  advanceHeight : UFWORD
  topSideBearing : FWORD

/-- What follows the entries of `vmtx`: a bearing for each glyph without an advance of its own. -/
record TopSideBearings (count : Nat) in "vmtx" "Table formats (2)" where
  topSideBearing "topSideBearing[]" : FWORD[count]

/-- The y coordinate of a glyph's vertical origin. -/
record VertOriginYMetrics in "vorg" "VertOriginYMetrics record" where
  glyphIndex : uint16
  vertOriginY : int16

/-- The vertical origins of a font with CFF outlines. -/
record Vorg in "vorg" "VerticalOrigin table" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  defaultVertOriginY : int16
  numVertOriginYMetrics : uint16
  vertOriginYMetrics : VertOriginYMetrics[numVertOriginYMetrics]

end Fonts
