-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Store
import Fonts.Gen.Numbers

/-!
# `HVAR`, `VVAR` and `MVAR`

How they are stored. What is done with them is in `Fonts.Variations.Metrics`.
-/

namespace Fonts

/-- The table `HVAR`. -/
record Hvar in "hvar" "Horizontal metrics variations table" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  itemVariationStoreOffset : Offset32 → ItemVariationStore
  advanceWidthMappingOffset : Offset32 → DeltaSetIndexMap
  lsbMappingOffset : Offset32 → DeltaSetIndexMap
  rsbMappingOffset : Offset32 → DeltaSetIndexMap

/-- The table `VVAR`. -/
record Vvar in "vvar" "Vertical metrics variations table" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  itemVariationStoreOffset : Offset32 → ItemVariationStore
  advanceHeightMappingOffset : Offset32 → DeltaSetIndexMap
  tsbMappingOffset : Offset32 → DeltaSetIndexMap
  bsbMappingOffset : Offset32 → DeltaSetIndexMap
  vOrgMappingOffset : Offset32 → DeltaSetIndexMap

/-- What a font-wide value changes by. -/
record ValueRecord in "mvar" "ValueRecord" where
  valueTag : Tag
  deltaSetOuterIndex : uint16
  deltaSetInnerIndex : uint16

/-- The table `MVAR`. The size of a record is above 0, also where there is none (`mvar/Metrics variations table/4`); one without records is
read with a size of 0 too, for that means nothing else. There is a store exactly when there are records (`mvar/Metrics variations table/7`).
The records are in the order of their tags (`mvar/Metrics variations table/9`), and here a record is found in any order. -/
record Mvar in "mvar" "Metrics variations table" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  reserved₁ "(reserved)" : uint16
  valueRecordSize : uint16
  valueRecordCount : uint16
  itemVariationStoreOffset : Offset16 → ItemVariationStore
  valueRecords "valueRecords[valueRecordCount]" : ValueRecord[valueRecordCount; valueRecordSize]

end Fonts
