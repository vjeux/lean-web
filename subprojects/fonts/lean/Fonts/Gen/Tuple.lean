-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Space
import Fonts.Table.Parts
import Fonts.Gen.Numbers

/-!
# Tuple variation stores: `gvar` and `cvar`

How they are stored. What is done with them is in `Fonts.Variations.Tuple`.
-/

namespace Fonts

/-- A place in the variation space: a coordinate for each axis of the font (`otvarcommonformats/Tuple record/2`). -/
record Tuple (axisCount : Nat) in "otvarcommonformats" "Tuple record" where
  coordinates : F2DOT14[axisCount]

/-- What the deltas of one region begin with. `tupleIndex` says whether the peak is here or among the tuples that the glyphs share, whether
the region has its own start and end, and whether the deltas have their own numbers of points. In `cvar` the peak is always here
(`otvarcommonformats/TupleVariationHeader/6`). -/
record TupleVariationHeader (axisCount : Nat) in "otvarcommonformats" "TupleVariationHeader" where
  variationDataSize : uint16
  tupleIndex : uint16
  peakTuple : Tuple(axisCount) if (has tupleIndex TupleIndex.EMBEDDED_PEAK_TUPLE)
  intermediateStartTuple : Tuple(axisCount) if (has tupleIndex TupleIndex.INTERMEDIATE_REGION)
  intermediateEndTuple : Tuple(axisCount) if (has tupleIndex TupleIndex.INTERMEDIATE_REGION)

/-- The deltas of a glyph. -/
record GlyphVariationData (axisCount : Nat) in "otvarcommonformats" "GlyphVariationData header" where
  tupleVariationCount : uint16
  dataOffset : Offset16 → "serialized data"
  tupleVariationHeaders "tupleVariationHeaders[tupleVariationCount]" : each TupleVariationHeader(axisCount)[tupleVariationCount &&& TupleVariationCount.COUNT_MASK]

/-- The table `cvar`. -/
record Cvar (axisCount : Nat) in "cvar" "'cvar' table header",
    "otvarcommonformats" "'cvar' table header" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  tupleVariationCount : uint16
  dataOffset : Offset16 → "serialized data"
  tupleVariationHeaders "tupleVariationHeaders[tupleVariationCount]" : each TupleVariationHeader(axisCount)[tupleVariationCount &&& TupleVariationCount.COUNT_MASK]

/-- The tuples that the glyphs share. -/
record SharedTuples (axisCount sharedTupleCount : Nat) in "gvar" "Shared tuples array" where
  sharedTuples : Tuple(axisCount)[sharedTupleCount]

/-- The table `gvar`. -/
record Gvar in "gvar" "'gvar' header" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  axisCount : uint16
  sharedTupleCount : uint16
  sharedTuplesOffset : Offset32 → SharedTuples(axisCount, sharedTupleCount)
  glyphCount : uint16
  flags : uint16
  glyphVariationDataArrayOffset : Offset32 → "array of glyph variation data"
  glyphVariationDataOffsets : "Offset16 or Offset32" GlyphVariationOffset(flags)[glyphCount + 1]

end Fonts
