-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Common
import Fonts.Gen.Numbers

/-!
# `MERG`: which glyphs are joined before they are smoothed

How the table is stored, and what it says of a run of glyphs (the page `merg` of the OpenType specification). A font without the
table asks for glyphs that are always joined first (`merg#/12`), and no browser reads the table.
-/

namespace Fonts.Merg

/-- The entries of one class of a first glyph, for each class of the second one. -/
record MergeEntryRow (mergeClassCount : Nat) in "merg" "MergeEntryRow record" where
  mergeEntries : uint8[mergeClassCount]

/-- The entries of all pairs of classes. -/
record MergeEntryTable (mergeClassCount : Nat) in "merg" "MergeEntry table" where
  mergeEntryRows : MergeEntryRow(mergeClassCount)[mergeClassCount]

/-- The array that `offsetToClassDefOffsets` leads to, which the page describes in prose (`merg#table-formats`). Its offsets count from the
start of the table. -/
record ClassDefOffsets (classDefCount : Nat) (table : Bytes) where
  classDefOffsets : Offset16[classDefCount] → Common.ClassDef from table

/-- The start of the table. -/
record MergHeader in "merg" "MergHeader" where
  version : uint16
  mergeClassCount : uint16
  mergeDataOffset : Offset16 → MergeEntryTable(mergeClassCount)
  classDefCount : uint16
  offsetToClassDefOffsets : Offset16 → ClassDefOffsets(classDefCount, here)

end Fonts.Merg
