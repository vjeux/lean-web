import Fonts.Gen.Tuple
import Fonts.Table.Head
import Fonts.Variations.Region
import Fonts.Variations.Space

/-!
# Tuple variation stores

Where a font keeps the deltas of all points of a glyph (`gvar`), or of the values that its instructions use (`cvar`): for each region the
numbers of the points that move, and how far each one does (`otvarcommonformats#tuple-variation-store`). -/

namespace Fonts

/-! ## Packed numbers -/

/-- Numbers of points: a count, then runs of differences. `none` stands for all points. Gives the offset after them.
[`otvarcommonformats#packed-point-numbers/11,12,14-20,22-27,29-33`] -/
def readPackedPoints (b : Bytes) (offset : Nat) : Read (Option (Array Nat) × Nat) := do
  let first ← b.u8 offset
  if first = 0 then return (none, offset + 1)
  let (count, offset) ← if first < 0x80 then pure (first, offset + 1)
    else pure ((first - 0x80) * 0x100 + (← b.u8 (offset + 1)), offset + 2)
  let mut points := Array.emptyWithCapacity count
  let mut offset := offset
  let mut last := 0
  for _ in [0:count] do
    if points.size ≥ count then break
    let control ← b.u8 offset
    offset := offset + 1
    let words := has control PointRun.POINTS_ARE_WORDS
    for _ in [0:min ((control &&& PointRun.POINT_RUN_COUNT_MASK) + 1) (count - points.size)] do
      last := last + (← if words then b.u16 offset else b.u8 offset)
      offset := offset + if words then 2 else 1
      points := points.push last
  return (some points, offset)

/-- `count` deltas, in runs, and the offset after them.
[`otvarcommonformats#packed-deltas/7,11-14,16`] -/
def readPackedDeltas (b : Bytes) (offset count : Nat) : Read (Array Int × Nat) := do
  let mut deltas := Array.emptyWithCapacity count
  let mut offset := offset
  for _ in [0:count] do
    if deltas.size ≥ count then break
    let control ← b.u8 offset
    offset := offset + 1
    let run := min ((control &&& DeltaRun.DELTA_RUN_COUNT_MASK) + 1) (count - deltas.size)
    if has control DeltaRun.DELTAS_ARE_ZERO then
      deltas := deltas ++ Array.replicate run 0
    else
      let words := has control DeltaRun.DELTAS_ARE_WORDS
      for _ in [0:run] do
        deltas := deltas.push (← if words then b.i16 offset else b.i8 offset)
        offset := offset + if words then 2 else 1
  return (deltas, offset)

/-- spec 064 FR3: the standard's own example of packed deltas.
[`otvarcommonformats#packed-deltas/18-24`] -/
theorem packed_deltas_of_the_standard :
    (readPackedDeltas (.ofFile ⟨#[0x03, 0x0A, 0x97, 0x00, 0xC6, 0x87, 0x41, 0x10, 0x22, 0xFB, 0x34]⟩) 0 14).toOption =
      some (#[10, -105, 0, -58, 0, 0, 0, 0, 0, 0, 0, 0, 4130, -1228], 11) := by
  decide +kernel

/-! ## The store -/

/-- One region with what moves in it. -/
structure TupleVariation where
  /-- Where the region has its peak, and where it starts and ends if the peak alone does not say it. -/
  peak : Tuple
  ends? : Option (Tuple × Tuple) := none
  /-- The bytes of the points and the deltas. -/
  data : Bytes
  /-- The numbers of the points, if they are not in `data`; `none` for all points. -/
  shared : Option (Option (Array Nat))
deriving Inhabited

/-- The region, axis by axis.
[`gvar#glyph-variations-table-format/3`, `gvar#processing-the-gvar-table/2`] -/
def TupleVariation.region (v : TupleVariation) : Read (Array RegionAxisCoordinates) := do
  let peak ← v.peak.coordinates.toArray
  match v.ends? with
  | some (start, end_) =>
    let start ← start.coordinates.toArray
    let end_ ← end_.coordinates.toArray
    return (Array.range peak.size).map fun i => ⟨start[i]!, peak[i]!, end_[i]!⟩
  | none => return peak.map .ofPeak

/-- The variations of a store: its headers, and where its serialized data is. The numbers of points that several share
come first in the data, if there are any.
[`gvar#glyph-variations-table-format/5`, `gvar#the-glyphvariationdata-table-array/7,8,11,12`, `otvarcommonformats#differences-between-gvar-and-cvar-tables/3`,
`otvarcommonformats#serialized-data/1-5,7,8,17`, `otvarcommonformats#tuple-records/1`, `otvarcommonformats#tuple-variation-store/2,3,5,6,10-12`,
`otvarcommonformats#tuple-variation-store-header/5`, `otvarcommonformats#tuplevariationheader/5,6,11,21,22`] -/
def readTupleVariations (b : Bytes) (count dataOffset : Nat) (headers : Array TupleVariationHeader)
    (sharedTuples : Elems Tuple) : Read (Array TupleVariation) := do
  let mut offset := dataOffset
  let mut shared : Option (Array Nat) := none
  if has count TupleVariationCount.SHARED_POINT_NUMBERS then (shared, offset) ← readPackedPoints b offset
  let mut all := Array.emptyWithCapacity headers.size
  for h in headers do
    all := all.push {
      peak := ← match h.peakTuple with
        | some peak => pure peak
        | none => sharedTuples.get (h.tupleIndex &&& TupleIndex.TUPLE_INDEX_MASK)
      ends? := h.intermediateStartTuple.bind fun start => h.intermediateEndTuple.map (start, ·)
      data := ← b.sub offset h.variationDataSize
      shared := if has h.tupleIndex TupleIndex.PRIVATE_POINT_NUMBERS then none else some shared }
    offset := offset + h.variationDataSize
  return all

namespace TupleVariation

/-- The points of a variation, `none` for all of them, and its deltas: `lists` lists, the second one after the first (x and y in `gvar`).
They are one sequence, twice as many numbers as there are points, so a run can go on from one list to the next.
[`gvar#inferred-deltas-for-un-referenced-point-numbers/1,2`, `gvar#processing-the-gvar-table/7`, `gvar#the-glyphvariationdata-table-array/9`,
`otvarcommonformats#differences-between-gvar-and-cvar-tables/9,18`, `otvarcommonformats#packed-deltas/1,4,5,8-10`, `otvarcommonformats#packed-point-numbers/1,5`,
`otvarcommonformats#processing-tuple-variation-store-data/11`, `otvarcommonformats#serialized-data/9-11,13,15`] -/
def deltas (v : TupleVariation) (pointCount lists : Nat) : Read (Option (Array Nat) × Array (Array Int)) := do
  let (points, offset) ← match v.shared with
    | some points => pure (points, 0)
    | none => readPackedPoints v.data 0
  let count := (points.map (·.size)).getD pointCount
  let (all, _) ← readPackedDeltas v.data offset (lists * count)
  return (points, (Array.range lists).map fun k => all.extract (k * count) ((k + 1) * count))

end TupleVariation

/-! ## The table `gvar` -/

/-- The variations of a font's glyphs. -/
structure GlyphVariations where
  bytes : Bytes
  header : Gvar
  sharedTuples : Elems Tuple
deriving Inhabited

/-- The table `gvar`, if the font has one.
[`gvar#/3`, `gvar#glyph-variations-table-format/1`, `gvar#introduction/1`, `gvar#shared-tuples-array/1`, `otvaroverview#variation-data-tables-and-miscellaneous-requirements/22`] -/
def Font.glyphVariations? (f : Font) : Read (Option GlyphVariations) := do
  let some (bytes, header, axisCount) ← f.variationTable? (.of "gvar") Gvar.read | return none
  sameAxes axisCount header.axisCount
  -- the number of glyphs is that of the font (`gvar/'gvar' header/9`)
  unless header.glyphCount = (← f.numGlyphs) do throw "gvar has another number of glyphs than maxp"
  let sharedTuples ← if header.sharedTupleCount = 0 then pure default else SharedTuples.sharedTuples <$> header.sharedTuplesOffset.get
  return some { bytes, header, sharedTuples }

/-- The bytes that a glyph has.
[`gvar#glyph-variations-table-format/8,9,11,12,14,15`, `gvar#introduction/2`, `gvar#the-glyphvariationdata-table-array/2`] -/
def GlyphVariations.data (v : GlyphVariations) (glyph : Nat) : Read Bytes := do
  let first := (← v.header.glyphVariationDataOffsets.get glyph).offset
  let last := (← v.header.glyphVariationDataOffsets.get (glyph + 1)).offset
  if last < first then throw "the offsets of gvar are not in order"
  if last = first then return .empty
  v.bytes.sub (v.header.glyphVariationDataArrayOffset.offset + first) (last - first)

/-- The variations that such bytes describe. A glyph without bytes has none.
[`gvar#glyph-variations-table-format/2`, `gvar#introduction/3`, `gvar#the-glyphvariationdata-table-array/3,4,6`, `otvarcommonformats#processing-tuple-variation-store-data/3`] -/
def GlyphVariations.read (v : GlyphVariations) (b : Bytes) : Read (Array TupleVariation) := do
  if b.size = 0 then return #[]
  let data ← GlyphVariationData.read v.header.axisCount b
  readTupleVariations b data.tupleVariationCount data.dataOffset.offset data.tupleVariationHeaders v.sharedTuples

end Fonts
