-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `SVG `: glyphs as SVG documents

How the table is stored (the page `svg` of the OpenType specification).
-/

namespace Fonts.Svg

/-- A range of glyphs that are in one document, as text or packed with gzip. The glyph with the number n is its element with the id
`glyph<n>`. Neither the offset nor the length is 0 (`svg/SVGDocumentRecord/4`). -/
record SVGDocumentRecord (table : Bytes) in "svg" "SVGDocumentRecord" where
  startGlyphID : uint16
  endGlyphID : uint16
  svgDocOffset : Offset32 → "SVG document" from table
  svgDocLength : uint32

/-- The documents, in the order of their glyphs. There is one at least (`svg/SVGDocumentList/2`). -/
record SVGDocumentList in "svg" "SVGDocumentList" where
  numEntries : uint16
  documentRecords : SVGDocumentRecord(here)[numEntries]

/-- The start of the table, which always has a list (`svg/SVG Header/4`). -/
record Header in "svg" "SVG Header" where
  version : uint16
  svgDocumentListOffset : Offset32 → SVGDocumentList
  reserved : uint32

end Fonts.Svg
