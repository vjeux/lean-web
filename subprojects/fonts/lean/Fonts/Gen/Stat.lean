-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `STAT`: names for styles

How the table is stored (the page `stat` of the OpenType specification).
-/

namespace Fonts.Stat

/-- An axis of the design, its name, and its place in the names of faces. -/
record AxisRecord in "stat" "AxisRecord" where
  axisTag : Tag
  axisNameID : uint16
  axisOrdering : uint16

/-- A name for a value. Here and in the other formats `axisIndex` names an axis that is there (`stat/AxisValueFormat1/3`,
`stat/AxisValueFormat2/3`, `stat/AxisValueFormat3/3`, `stat/AxisValue record/2`). -/
record AxisValueFormat1 in "stat" "AxisValueFormat1" where
  format : uint16
  axisIndex : uint16
  flags : uint16
  valueNameID : uint16
  value : Fixed

/-- A name for a range of values. -/
record AxisValueFormat2 in "stat" "AxisValueFormat2" where
  format : uint16
  axisIndex : uint16
  flags : uint16
  valueNameID : uint16
  nominalValue : Fixed
  rangeMinValue : Fixed
  rangeMaxValue : Fixed

/-- A name for a value, and the value that is its bold, or the like. -/
record AxisValueFormat3 in "stat" "AxisValueFormat3" where
  format : uint16
  axisIndex : uint16
  flags : uint16
  valueNameID : uint16
  value : Fixed
  linkedValue : Fixed

/-- A value on an axis. -/
record AxisValue in "stat" "AxisValue record" where
  axisIndex : uint16
  value : Fixed

/-- A name for values on several axes together. -/
record AxisValueFormat4 in "stat" "AxisValueFormat4" where
  format : uint16
  axisCount : uint16
  flags : uint16
  valueNameID : uint16
  axisValues : AxisValue[axisCount]

/-- A name for a value of an axis. One in a format that nobody knows can be left out, and is a fault of its own here. -/
variants AxisValueTable by uint16 where
  | 1 => format1 : AxisValueFormat1
  | 2 => format2 : AxisValueFormat2
  | 3 => format3 : AxisValueFormat3
  | 4 => format4 : AxisValueFormat4

/-- The axes of the design, as many bytes after each other as `designAxisSize` says (`stat#style-attributes-header/15`). Without axes it
says nothing, and fonts have 0 there. -/
record DesignAxes (designAxisCount designAxisSize : Nat) where
  designAxes "designAxes[designAxisCount]" : AxisRecord[designAxisCount; designAxisSize]

/-- Where the axis values are. Their offsets count from the start of this array. -/
record AxisValueOffsets (axisValueCount : Nat) where
  axisValueOffsets : Offset16[axisValueCount] → AxisValueTable

/-- The start of the table. Every axis of `fvar` is here (`stat/Style attributes header/5`), and values are of axes (`stat/Style attributes
header/6`). An offset is 0 exactly when there is nothing of what it leads to (`stat/Style attributes header/8,11`). Version 1.0 ends before
`elidedFallbackNameID` (`stat#style-attributes-header`). -/
record Header in "stat" "Style attributes header" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  designAxisSize : uint16
  designAxisCount : uint16
  designAxesOffset : Offset32 → DesignAxes(designAxisCount, designAxisSize)
  axisValueCount : uint16
  offsetToAxisValueOffsets : Offset32 → AxisValueOffsets(axisValueCount)
  elidedFallbackNameID : uint16 if (minorVersion ≥ 1)

end Fonts.Stat
