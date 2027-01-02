-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Common
import Fonts.Table.Device
import Fonts.Gen.Store
import Fonts.Gen.Numbers

/-!
# `BASE`: baselines

How the table is stored (the page `base` of the OpenType specification).
-/

namespace Fonts.Base

/-- The baselines, in the order of their tags (`base/BaseTagList table/2`). -/
record BaseTagList in "base" "BaseTagList table" where
  baseTagCount : uint16
  baselineTags : Tag[baseTagCount]

/-- A place in design units. -/
record BaseCoordFormat1 in "base" "BaseCoordFormat1 table: Design units only" where
  format : uint16
  coordinate : int16

/-- The same, and the point of a glyph that is there: after hinting that is where the baseline is. -/
record BaseCoordFormat2 in "base" "BaseCoordFormat2 table: Design units plus contour point" where
  format : uint16
  coordinate : int16
  referenceGlyph : uint16
  baseCoordPoint : uint16

/-- A place in design units, with corrections for sizes or instances. -/
record BaseCoordFormat3 in "base" "BaseCoordFormat3 table: Design units plus Device or VariationIndex table" where
  format : uint16
  coordinate : int16
  deviceOffset : Offset16 → Common.DeviceTable

/-- A place on the axis across the line. -/
variants BaseCoord by uint16 where
  | 1 => format1 : BaseCoordFormat1
  | 2 => format2 : BaseCoordFormat2
  | 3 => format3 : BaseCoordFormat3

/-- The baseline of a script, and where each baseline of the list is in its glyphs: as many as the list has (`base/BaseValues table/2`). -/
record BaseValues in "base" "BaseValues table" where
  defaultBaselineIndex : uint16
  baseCoordCount : uint16
  baseCoordOffsets : Offset16[baseCoordCount] → BaseCoord

/-- How far glyphs reach when a feature is on. The feature is one that `GSUB` or `GPOS` has (`base/FeatMinMax record/1`). -/
record FeatMinMax (table : Bytes) in "base" "FeatMinMax record" where
  featureTag : Tag
  minCoordOffset : Offset16 → BaseCoord from table
  maxCoordOffset : Offset16 → BaseCoord from table

/-- How far the glyphs of a script or a language reach from the baseline. -/
record MinMax in "base" "MinMax table" where
  minCoordOffset : Offset16 → BaseCoord
  maxCoordOffset : Offset16 → BaseCoord
  featMinMaxCount : uint16
  featMinMaxRecords : FeatMinMax(here)[featMinMaxCount]

/-- A language whose glyphs reach further or less far than those of its script. -/
record BaseLangSys (table : Bytes) in "base" "BaseLangSys record" where
  baseLangSysTag : Tag
  minMaxOffset : Offset16 → MinMax from table

/-- The baselines of a script, and how far its glyphs reach. -/
record BaseScript in "base" "BaseScript table" where
  baseValuesOffset : Offset16 → BaseValues
  defaultMinMaxOffset : Offset16 → MinMax
  baseLangSysCount : uint16
  baseLangSysRecords : BaseLangSys(here)[baseLangSysCount]

/-- A script by its tag. -/
record BaseScriptRecord (table : Bytes) in "base" "BaseScriptRecord" where
  baseScriptTag : Tag
  baseScriptOffset : Offset16 → BaseScript from table

/-- The scripts, in the order of their tags. -/
record BaseScriptList in "base" "BaseScriptList table" where
  baseScriptCount : uint16
  baseScriptRecords : BaseScriptRecord(here)[baseScriptCount]

/-- The baselines of text in one direction. -/
record Axis in "base" "Axis table" where
  baseTagListOffset : Offset16 → BaseTagList
  baseScriptListOffset : Offset16 → BaseScriptList

/-- The start of the table (`base#base-header`): an axis for each direction of text, without an offset for a direction that has no values.
-/
record Header in "base" "BASE Header, version 1.0" to vertAxisOffset,
    "base" "BASE Header, version 1.1" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  horizAxisOffset : Offset16 → Axis
  vertAxisOffset : Offset16 → Axis
  itemVarStoreOffset : Offset32 → ItemVariationStore if (minorVersion ≥ 1)

end Fonts.Base
