import Fonts.Gen.CffNotes
import Fonts.Gen.Numbers

/-!
# The operators of CFF in both of its versions

Adobe #5176 has the operators of DICTs, #5177 those of charstrings, and OpenType's page `cff2` its own of both; all of these tables are
generated. An operator that `CFF2` has kept has the number that it had, most often under another name.
-/

namespace Fonts.Cff

/-- The one operator of a FontDICT of `CFF2` (`cff2#fontdict`): the size of its PrivateDICT, and where that is, from the start of the
table; both are 0 for an empty one (`cff2#fontdict/7`). -/
def FontDict2.PrivateDICTOffset : Nat := 0x12

/-- The operators that the DICTs of `CFF2` can have: those of the TopDICT, of a FontDICT and of a PrivateDICT, but for `blend`, which only
changes numbers. -/
def operators2 : List Nat := [
  TopDict2.CharStringINDEXOffset, TopDict2.VariationStoreOffset, TopDict2.FontMatrix, TopDict2.FontDICTINDEXOffset,
  TopDict2.FontDICTSelectOffset, FontDict2.PrivateDICTOffset, PrivateDict2.BlueValues, PrivateDict2.OtherBlues, PrivateDict2.FamilyBlues,
  PrivateDict2.FamilyOtherBlues, PrivateDict2.BlueScale, PrivateDict2.BlueShift, PrivateDict2.BlueFuzz, PrivateDict2.StdHW,
  PrivateDict2.StdVW, PrivateDict2.StemSnapH, PrivateDict2.StemSnapV, PrivateDict2.LanguageGroup, PrivateDict2.ExpansionFactor,
  PrivateDict2.LocalSubrINDEXOffset, PrivateDict2.vsindex]

/-- The numbers of a table. -/
def numbersOf (tables : List Values) : List Nat := tables.flatMap fun t => t.rows.map (·.1.toNat)

-- those of the two summaries without `blend`, and that of a FontDICT
#guard (operators2.filter (· ≠ FontDict2.PrivateDICTOffset)).mergeSort =
  ((numbersOf (TopDict2.tables ++ PrivateDict2.tables)).filter (· ≠ PrivateDict2.blend)).mergeSort

-- what both versions have, they have under one number: the operators that code for both uses
#guard (TopDict.CharStrings, TopDict.Private, TopDict.FontMatrix, TopDict.FDArray, TopDict.FDSelect, PrivateDict.Subrs) =
  (TopDict2.CharStringINDEXOffset, FontDict2.PrivateDICTOffset, TopDict2.FontMatrix, TopDict2.FontDICTINDEXOffset,
    TopDict2.FontDICTSelectOffset, PrivateDict2.LocalSubrINDEXOffset)
#guard CharString2.tables.all fun t => t.rows.all fun (n, _, name) =>
  ["vsindex", "blend"].contains name || CharString.tables.any fun s => s.rows.any fun (m, _, other) => n = m && name = other

end Fonts.Cff
