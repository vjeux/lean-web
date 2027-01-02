-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Table.Parts
import Fonts.Gen.Numbers

/-!
# Regions of the variation space, and item variation stores

How they are stored. What is done with them is in `Fonts.Variations.Region` and `Fonts.Variations.Store`.
-/

namespace Fonts

/-- Where a region begins, is strongest and ends, on one axis. -/
record RegionAxisCoordinates in "otvarcommonformats" "RegionAxisCoordinates record" where
  startCoord : F2DOT14
  peakCoord : F2DOT14
  endCoord : F2DOT14

/-- A region of the variation space. -/
record VariationRegion (axisCount : Nat) in "otvarcommonformats" "VariationRegion record" where
  regionAxes : RegionAxisCoordinates[axisCount]

/-- The regions of a store, over all axes of the font, and at most 32,767 of them (`otvarcommonformats/VariationRegionList/2,4`). What reads
a store checks the axes, and any `regionCount` is read. -/
record VariationRegionList in "otvarcommonformats" "VariationRegionList" where
  axisCount : uint16
  regionCount : uint16
  variationRegions : VariationRegion(axisCount)[regionCount]

/-- A part of a store: rows for the same regions. -/
record ItemVariationData in "otvarcommonformats" "ItemVariationData subtable" where
  itemCount : uint16
  wordDeltaCount : uint16
  regionIndexCount : uint16
  regionIndexes : uint16[regionIndexCount]
  deltaSets : DeltaSet(wordDeltaCount, regionIndexCount)[itemCount]

/-- The header of a store. -/
record ItemVariationStore in "otvarcommonformats" "ItemVariationStore table" where
  format : uint16
  variationRegionListOffset : Offset32 → VariationRegionList
  itemVariationDataCount : uint16
  itemVariationDataOffsets : Offset32[itemVariationDataCount] → ItemVariationData

/-- A map with a number of entries of 16 bits. -/
record DeltaSetIndexMapFormat0 in "otvarcommonformats" "DeltaSetIndexMap format 0" where
  format : uint8
  entryFormat : uint8
  mapCount : uint16
  mapData "mapData[variable]" : uint8[mapCount * entrySize entryFormat]

/-- A map with a number of entries of 32 bits. -/
record DeltaSetIndexMapFormat1 in "otvarcommonformats" "DeltaSetIndexMap format 1" where
  format : uint8
  entryFormat : uint8
  mapCount : uint32
  mapData "mapData[variable]" : uint8[mapCount * entrySize entryFormat]

/-- Which row of a store each value of a table uses. -/
variants DeltaSetIndexMap by uint8 where
  | 0 => format0 : DeltaSetIndexMapFormat0
  | 1 => format1 : DeltaSetIndexMapFormat1

end Fonts
