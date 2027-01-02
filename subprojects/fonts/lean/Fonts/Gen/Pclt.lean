-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `PCLT`: a font for printers with PCL 5

How the table is stored, and what its numbers mean (the page `pclt` of the OpenType specification). OpenType advises against the
table (`pclt#/2`), and no browser reads it.
-/

namespace Fonts.Pclt

/-- The table. Its version is 1.0 (`pclt#majorversion-and-minorversion`). -/
record Pclt in "pclt" "" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  fontNumber : uint32
  pitch : uint16
  xHeight : uint16
  style : uint16
  typeFamily : uint16
  capHeight : uint16
  symbolSet : uint16
  typeface : int8[16]
  characterComplement : int8[8]
  fileName : int8[6]
  strokeWeight : int8
  widthType : int8
  serifStyle : uint8
  reserved "(reserved—set to 0)" : uint8

end Fonts.Pclt
