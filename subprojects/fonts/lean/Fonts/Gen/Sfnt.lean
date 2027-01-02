-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# The directory of a font file, and that of a collection

`Fonts.Sfnt` finds tables by them.
-/

namespace Fonts

/-- Where a table is. The offset is from the beginning of the file, in a collection too, and `Font.table?` follows it. -/
record TableRecord in "otff" "TableRecord" where
  tableTag : Tag
  checksum : uint32
  offset : Offset32
  length : uint32

/-- The table directory (`otff#table-directory`). The three fields that help a binary search are not used, as is recommended
(`otff#table-directory/20`): `searchFields` has them from the number of tables. -/
record TableDirectory in "otff" "TableDirectory" where
  sfntVersion : uint32
  numTables : uint16
  searchRange : uint16
  entrySelector : uint16
  rangeShift : uint16
  tableRecords : TableRecord[numTables]

/-- The start of a font collection. In version 2.0 it can have a digital signature. -/
record TTCHeader in "otff" "TTCHeader Version 1.0" to tableDirectoryOffsets,
    "otff" "TTCHeader Version 2.0" where
  ttcTag : Tag
  majorVersion : uint16 known 1, 2
  minorVersion : uint16
  numFonts : uint32
  tableDirectoryOffsets : Offset32[numFonts]
  dsigTag : uint32 if (majorVersion ≥ 2)
  dsigLength : uint32 if (majorVersion ≥ 2)
  dsigOffset : uint32 if (majorVersion ≥ 2)

end Fonts
