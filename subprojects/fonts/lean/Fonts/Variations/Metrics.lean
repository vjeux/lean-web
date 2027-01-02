import Fonts.Gen.Metrics
import Fonts.Variations.Store
import Fonts.Table.Os2

/-!
# Metrics of an instance

What the metrics of a font change by at an instance: `HVAR` and `VVAR` for the advances and bearings of glyphs, `MVAR`
for the values of the whole font.
-/

namespace Fonts

/-- The variations of advances and bearings, in one direction.
[`hvar#/1-3,14,17-19,25`, `hvar#table-formats/7,11`, `vvar#/1-4`, `vvar#table-formats/7,10,12`] -/
structure MetricsVariations where
  store : ItemVariations
  /-- The rows of the advances. Without a map, a glyph's row is its own number, in the first part. -/
  advances? : Option DeltaSetIndexMap
  /-- The rows of the bearings on the left, or on the top. Without a map there are none. -/
  bearings? : Option DeltaSetIndexMap
  /-- The rows of the bearings on the right, or at the bottom, in the same way. -/
  farBearings? : Option DeltaSetIndexMap := none
  /-- The rows of the vertical origins. -/
  origins? : Option DeltaSetIndexMap := none
deriving Inhabited

/-- The table `HVAR`, if the font has one.
[`hvar#table-formats/5,6,8`, `otvaroverview#variation-data-tables-and-miscellaneous-requirements/34,42`] -/
def Font.hvar? (f : Font) : Read (Option MetricsVariations) := do
  let some (_, t, axisCount) ← f.variationTable? (.of "HVAR") Hvar.read | return none
  return some {
    store := ← t.itemVariationStoreOffset.read (ItemVariations.read · axisCount)
    advances? := ← t.advanceWidthMappingOffset.get?
    bearings? := ← t.lsbMappingOffset.get?
    farBearings? := ← t.rsbMappingOffset.get? }

/-- The table `VVAR`, if the font has one.
[`vvar#table-formats/5,6,8`] -/
def Font.vvar? (f : Font) : Read (Option MetricsVariations) := do
  let some (_, t, axisCount) ← f.variationTable? (.of "VVAR") Vvar.read | return none
  return some {
    store := ← t.itemVariationStoreOffset.read (ItemVariations.read · axisCount)
    advances? := ← t.advanceHeightMappingOffset.get?
    bearings? := ← t.tsbMappingOffset.get?
    farBearings? := ← t.bsbMappingOffset.get?
    origins? := ← t.vOrgMappingOffset.get? }

/-- The row of a glyph's advance.
[`hvar#processing/3`, `hvar#table-formats/9,10,12`, `otvarcommonformats#associating-target-items-to-variation-data/7`, `vvar#/14`, `vvar#table-formats/9,11,13`] -/
def MetricsVariations.advanceRow (m : MetricsVariations) (glyph : Nat) : Read (Nat × Nat) :=
  match m.advances? with
  | some map => map.get glyph
  | none => return (0, glyph)

/-- The variations of font-wide values. -/
structure ValueVariations where
  records : Array ValueRecord
  store : ItemVariations
deriving Inhabited

/-- The table `MVAR`, if the font has one with values. -/
def Font.mvar? (f : Font) : Read (Option ValueVariations) := do
  let some (_, t, axisCount) ← f.variationTable? (.of "MVAR") Mvar.read | return none
  if t.valueRecordCount = 0 then return none
  return some { records := ← t.valueRecords.toArray, store := ← t.itemVariationStoreOffset.read (ItemVariations.read · axisCount) }

/-- What the value of a tag changes by at an instance.
[`mvar#/1,3,6-9,14`, `mvar#processing/1-4`, `mvar#table-formats/2,5,7`, `mvar#value-tags/1,7,12`, `otvaroverview#variation-data-tables-and-miscellaneous-requirements/11,12,27,30`] -/
def ValueVariations.delta (v : ValueVariations) (tag : Tag) (instance_ : Array Int) (mostBits : Nat := mostBits) (rounding : Rounding := .exact) : Read Rat :=
  match v.records.find? (·.valueTag = tag) with
  | some r => v.store.delta r.deltaSetOuterIndex r.deltaSetInnerIndex instance_ mostBits rounding
  | none => return 0

end Fonts
