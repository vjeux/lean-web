-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Common
import Fonts.Table.Device
import Fonts.Gen.Numbers

/-!
# `GPOS`: where glyphs are put

How the table is stored (the page `gpos` of the OpenType specification).
-/

namespace Fonts.Gpos

/-- The start of the table. -/
record Header in "gpos" "GPOS Header, version 1.0" to lookupListOffset,
    "gpos" "GPOS Header, version 1.1" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  scriptListOffset : Offset16 → Common.ScriptList
  featureListOffset : Offset16 → Common.FeatureList
  lookupListOffset : Offset16 → Common.LookupList
  featureVariationsOffset : Offset32 → Common.FeatureVariations if (minorVersion ≥ 1)

/-- By how much a glyph is moved, and its advance changed. `table` is the subtable whose record it is, or the `PairSet` table: that is where
its offsets count from. -/
record ValueRecord (valueFormat : Nat) (table : Bytes) in "gpos" "ValueRecord" where
  xPlacement : int16 if (has valueFormat ValueFormat.X_PLACEMENT)
  yPlacement : int16 if (has valueFormat ValueFormat.Y_PLACEMENT)
  xAdvance : int16 if (has valueFormat ValueFormat.X_ADVANCE)
  yAdvance : int16 if (has valueFormat ValueFormat.Y_ADVANCE)
  xPlaDeviceOffset : Offset16 → Common.DeviceTable from table if (has valueFormat ValueFormat.X_PLACEMENT_DEVICE)
  yPlaDeviceOffset : Offset16 → Common.DeviceTable from table if (has valueFormat ValueFormat.Y_PLACEMENT_DEVICE)
  xAdvDeviceOffset : Offset16 → Common.DeviceTable from table if (has valueFormat ValueFormat.X_ADVANCE_DEVICE)
  yAdvDeviceOffset : Offset16 → Common.DeviceTable from table if (has valueFormat ValueFormat.Y_ADVANCE_DEVICE)

/-- The same change for all glyphs of a set. -/
record SinglePosFormat1 in "gpos" "SinglePosFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  valueFormat : uint16
  valueRecord : ValueRecord(valueFormat, here)

/-- A change for each glyph, in the order of the coverage table. There are as many as the coverage table has glyphs (`gpos/SinglePosFormat2
subtable/4`). -/
record SinglePosFormat2 in "gpos" "SinglePosFormat2 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  valueFormat : uint16
  valueCount : uint16
  valueRecords : ValueRecord(valueFormat, here)[valueCount]

/-- The second glyph of a pair, and the changes of both. -/
record PairValue (valueFormat1 : Nat) (table : Bytes) (valueFormat2 : Nat) in "gpos" "PairValue record" where
  secondGlyph : uint16
  valueRecord1 : ValueRecord(valueFormat1, table)
  valueRecord2 : ValueRecord(valueFormat2, table)

/-- The pairs that begin with one glyph, in the order of the second one. -/
record PairSet (valueFormat1 valueFormat2 : Nat) in "gpos" "PairSet table" where
  pairValueCount : uint16
  pairValueRecords : PairValue(valueFormat1, here, valueFormat2)[pairValueCount]

/-- Changes for pairs of glyphs, by the first one. -/
record PairPosFormat1 in "gpos" "PairPosFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  valueFormat1 : uint16
  valueFormat2 : uint16
  pairSetCount : uint16
  pairSetOffsets : Offset16[pairSetCount] → PairSet(valueFormat1, valueFormat2)

/-- The changes for a pair of classes. -/
record Class2 (valueFormat1 : Nat) (table : Bytes) (valueFormat2 : Nat) in "gpos" "Class2 record" where
  valueRecord1 : ValueRecord(valueFormat1, table)
  valueRecord2 : ValueRecord(valueFormat2, table)

/-- The changes for the pairs that begin with one class. -/
record Class1 (class2Count valueFormat1 : Nat) (table : Bytes) (valueFormat2 : Nat) in "gpos" "Class1 record" where
  class2Records : Class2(valueFormat1, table, valueFormat2)[class2Count]

/-- Changes for pairs of classes. The first glyph has to be in the coverage table, too. -/
record PairPosFormat2 in "gpos" "PairPosFormat2 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  valueFormat1 : uint16
  valueFormat2 : uint16
  classDef1Offset : Offset16 → Common.ClassDef
  classDef2Offset : Offset16 → Common.ClassDef
  class1Count : uint16
  class2Count : uint16
  class1Records : Class1(class2Count, valueFormat1, here, valueFormat2)[class1Count]

/-- A place in design units. -/
record AnchorFormat1 in "gpos" "AnchorFormat1 table" where
  format : uint16
  xCoordinate : int16
  yCoordinate : int16

/-- The same, and the point of the outline that is there: after hinting that is where the glyph is attached. -/
record AnchorFormat2 in "gpos" "AnchorFormat2 table" where
  format : uint16
  xCoordinate : int16
  yCoordinate : int16
  anchorPoint : uint16

/-- A place in design units, with corrections for sizes or instances. -/
record AnchorFormat3 in "gpos" "AnchorFormat3 table" where
  format : uint16
  xCoordinate : int16
  yCoordinate : int16
  xDeviceOffset : Offset16 → Common.DeviceTable
  yDeviceOffset : Offset16 → Common.DeviceTable

/-- A place where a glyph is attached to another one. -/
variants Anchor by uint16 where
  | 1 => format1 : AnchorFormat1
  | 2 => format2 : AnchorFormat2
  | 3 => format3 : AnchorFormat3

/-- Where a glyph is attached to the one before it, and to the one after it. -/
record EntryExit (table : Bytes) in "gpos" "EntryExit record" where
  entryAnchorOffset : Offset16 → Anchor from table
  exitAnchorOffset : Offset16 → Anchor from table

/-- Glyphs that are written without a gap. -/
record CursivePosFormat1 in "gpos" "CursivePosFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  entryExitCount : uint16
  entryExitRecords : EntryExit(here)[entryExitCount]

/-- The class of a mark, and where it is attached. -/
record MarkRecord (table : Bytes) in "gpos" "MarkRecord" where
  markClass : uint16
  markAnchorOffset : Offset16 → Anchor from table

/-- The marks, in the order of their coverage table. -/
record MarkArray in "gpos" "MarkArray table" where
  markCount : uint16
  markRecords : MarkRecord(here)[markCount]

/-- Where marks are attached to a glyph, by the class of the mark. -/
record BaseRecord (markClassCount : Nat) (table : Bytes) in "gpos" "BaseRecord" where
  baseAnchorOffsets : Offset16[markClassCount] → Anchor from table

/-- The glyphs that marks are attached to, in the order of their coverage table. -/
record BaseArray (markClassCount : Nat) in "gpos" "BaseArray table" where
  baseCount : uint16
  baseRecords : BaseRecord(markClassCount, here)[baseCount]

/-- Marks on base glyphs. -/
record MarkBasePosFormat1 in "gpos" "MarkBasePosFormat1 subtable" where
  format : uint16
  markCoverageOffset : Offset16 → Common.Coverage
  baseCoverageOffset : Offset16 → Common.Coverage
  markClassCount : uint16
  markArrayOffset : Offset16 → MarkArray
  baseArrayOffset : Offset16 → BaseArray(markClassCount)

/-- Where marks are attached to a part of a ligature, by the class of the mark. -/
record ComponentRecord (markClassCount : Nat) (table : Bytes) in "gpos" "ComponentRecord" where
  ligatureAnchorOffsets : Offset16[markClassCount] → Anchor from table

/-- The parts of a ligature, in the order of the text. -/
record LigatureAttach (markClassCount : Nat) in "gpos" "LigatureAttach table" where
  componentCount : uint16
  componentRecords : ComponentRecord(markClassCount, here)[componentCount]

/-- The ligatures, in the order of their coverage table. -/
record LigatureArray (markClassCount : Nat) in "gpos" "LigatureArray table" where
  ligatureCount : uint16
  ligatureAttachOffsets : Offset16[ligatureCount] → LigatureAttach(markClassCount)

/-- Marks on ligatures. -/
record MarkLigPosFormat1 in "gpos" "MarkLigPosFormat1 subtable" where
  format : uint16
  markCoverageOffset : Offset16 → Common.Coverage
  ligatureCoverageOffset : Offset16 → Common.Coverage
  markClassCount : uint16
  markArrayOffset : Offset16 → MarkArray
  ligatureArrayOffset : Offset16 → LigatureArray(markClassCount)

/-- Where marks are attached to another mark, by their class. -/
record Mark2 (markClassCount : Nat) (table : Bytes) in "gpos" "Mark2 record" where
  mark2AnchorOffsets : Offset16[markClassCount] → Anchor from table

/-- The marks that others are attached to, in the order of their coverage table. -/
record Mark2Array (markClassCount : Nat) in "gpos" "Mark2Array table" where
  mark2Count : uint16
  mark2Records : Mark2(markClassCount, here)[mark2Count]

/-- Marks on marks. -/
record MarkMarkPosFormat1 in "gpos" "MarkMarkPosFormat1 subtable" where
  format : uint16
  mark1CoverageOffset : Offset16 → Common.Coverage
  mark2CoverageOffset : Offset16 → Common.Coverage
  markClassCount : uint16
  mark1ArrayOffset : Offset16 → MarkArray
  mark2ArrayOffset : Offset16 → Mark2Array(markClassCount)

/-- A subtable of another type at a 32-bit offset. -/
record PosExtensionFormat1 in "gpos" "PosExtensionFormat1 subtable" where
  format : uint16
  extensionLookupType : uint16
  extensionOffset : Offset32 → "lookup subtable"

/-- Changes of single glyphs. -/
variants SinglePos by uint16 where
  | 1 => format1 : SinglePosFormat1
  | 2 => format2 : SinglePosFormat2

/-- Changes of pairs of glyphs: kerning. -/
variants PairPos by uint16 where
  | 1 => format1 : PairPosFormat1
  | 2 => format2 : PairPosFormat2

/-- Glyphs that are written without a gap. -/
variants CursivePos by uint16 where
  | 1 => format1 : CursivePosFormat1

/-- Marks on base glyphs. -/
variants MarkBasePos by uint16 where
  | 1 => format1 : MarkBasePosFormat1

/-- Marks on ligatures. -/
variants MarkLigPos by uint16 where
  | 1 => format1 : MarkLigPosFormat1

/-- Marks on marks. -/
variants MarkMarkPos by uint16 where
  | 1 => format1 : MarkMarkPosFormat1

/-- A subtable that is further away. -/
variants PosExtension by uint16 where
  | 1 => format1 : PosExtensionFormat1

/-- What a lookup does, by its type. -/
variants LookupSubtable (lookupType : Nat) by lookupType where
  | 1 => single : SinglePos
  | 2 => pair : PairPos
  | 3 => cursive : CursivePos
  | 4 => markToBase : MarkBasePos
  | 5 => markToLigature : MarkLigPos
  | 6 => markToMark : MarkMarkPos
  | 7 => contextual : Common.SequenceContext
  | 8 => chainedContexts : Common.ChainedSequenceContext
  | 9 => extension : PosExtension

end Fonts.Gpos
