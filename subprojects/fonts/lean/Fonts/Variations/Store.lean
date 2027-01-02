import Fonts.Variations.Region
import Fonts.Variations.Space

/-!
# Item variation stores

Where a font keeps the deltas of single values: advances, metrics, anchors, paints (`otvarcommonformats#item-variation-store`). An item
has a row of deltas, one for each region that its part of the store names. A value finds its row by two numbers, or through a map. -/

namespace Fonts

/-- A store. A part whose offset is 0 is not there. -/
structure ItemVariations where
  regions : VariationRegionList
  data : Array (Option ItemVariationData)
deriving Inhabited

namespace ItemVariations

/-- Read a store of a font with so many axes. In `CFF2` the rows are not there, since the deltas are in the charstrings.
[`cff2#variationstore/6-9,16,30`, `otvarcommonformats#item-variation-store/3,5,9`, `otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/2-6`,
`otvarcommonformats#overview/40`, `otvarcommonformats#variation-data/1-3`, `otvarcommonformats#variation-regions/5`] -/
def read (b : Bytes) (axisCount : Nat) : Read ItemVariations := do
  let header ← ItemVariationStore.read b
  if header.format ≠ 1 then throw "an unknown format of an item variation store"
  let regions ← header.variationRegionListOffset.get
  -- a font without axes has no use for the regions
  unless axisCount = 0 do sameAxes axisCount regions.axisCount
  let data ← (← header.itemVariationDataOffsets.toArray).mapM (·.get?)
  return { regions, data }

/-- The regions of one part, by its number.
[`cff2#variationstore/10-14`] -/
def regionsOf (v : ItemVariations) (outer : Nat) : Read (Elems Nat) := do
  let some (some part) := v.data[outer]? | throw "no such part of an item variation store"
  return part.regionIndexes

/-- The deltas of an item, each with the number of its region. The numbers 0xFFFF and 0xFFFF stand for an item that
does not vary. An item that is not in the store does not vary either: the standard says so where a part is not there,
and nothing where a number is too large. -/
def row (v : ItemVariations) (outer inner : Nat) : Read (Array (Nat × Int)) := do
  let some (some part) := v.data[outer]? | return #[]
  if inner ≥ part.itemCount then return #[]
  return (← part.regionIndexes.toArray).zip (← part.deltaSets.get inner).deltaData

/-- A region of the store. -/
def region (v : ItemVariations) (k : Nat) : Read (Array RegionAxisCoordinates) := do
  (← v.regions.variationRegions.get k).regionAxes.toArray

/-- What an item changes by at an instance: the sum of its deltas, each by the scalar of its region. A row can name a region many
times, so its deltas are added up first, and each region is looked at once.
[`hvar#processing/7,9`, `mvar#/12,13`, `mvar#processing/6`, `otvarcommonformats#associating-target-items-to-variation-data/3`,
`otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/7,16-18`, `otvarcommonformats#overview/5,8-17,43`,
`otvarcommonformats#processing-item-variation-store-data/1-7`, `otvarcommonformats#processing-tuple-variation-store-data/4`, `otvarcommonformats#variation-data/4,5,24-26`,
`otvaroverview#algorithm-for-interpolation-of-instance-values/2,4,5,23,38-40,42-49,51-55`, `otvaroverview#coordinate-scales-and-normalization/53,54`, `otvaroverview#terminology/60,61,63`,
`otvaroverview#variation-data/1,3-5,25-27,74-76`, `otvaroverview#variation-space-default-instances-and-adjustment-deltas/16,20,36`] -/
def delta (v : ItemVariations) (outer inner : Nat) (instance_ : Array Int) (mostBits : Nat := mostBits) (rounding : Rounding := .exact) : Read Rat := do
  let sums ← (← v.row outer inner).foldlM (init := Array.replicate v.regions.regionCount (0 : Int)) fun sums (k, d) =>
    if k < sums.size then .ok (sums.modify k (· + d)) else throw "no such region in an item variation store"
  (List.range sums.size).foldlM (init := 0) fun sum k => do
    if sums[k]! = 0 then return sum
    bounded mostBits (sum + (← rounding.readScalar (← v.region k).toList instance_.toList mostBits) * sums[k]!)

/-- What a store adds to a value at the default: nothing, if it can be read. -/
def AddsNothingAtDefault (delta : ItemVariations → Nat → Nat → Array Int → Read Rat) : Prop :=
  ∀ v outer inner instance_, instance_.toList.all (· = 0) = true → ∀ d, delta v outer inner instance_ = .ok d → d = 0

/-- spec 064 FR3: at the default instance no item of a store changes. -/
theorem delta_default (most : Nat) : AddsNothingAtDefault (delta (mostBits := most)) := by
  intro v outer inner instance_ h d hd
  have hd : v.delta outer inner instance_ most = .ok d := hd
  unfold delta at hd
  -- one region more adds nothing
  have step : ∀ (total : Int) (k : Nat) (r : Rat), (do
      if total = 0 then return (0 : Rat)
      bounded most (0 + (← readScalar (← v.region k).toList instance_.toList most) * total) : Read Rat) = .ok r → r = 0 := by
    intro total k r hr
    split at hr
    next => cases hr; rfl
    next =>
      cases hk : v.region k with
      | error e => rw [hk] at hr; cases hr
      | ok region =>
        rw [hk] at hr
        cases hs : readScalar region.toList instance_.toList most with
        | error e =>
          have hr : (do bounded most (0 + (← readScalar region.toList instance_.toList most) * total) : Read Rat) = .ok r := hr
          rw [hs] at hr
          cases hr
        | ok s =>
          have hr : (do bounded most (0 + (← readScalar region.toList instance_.toList most) * total) : Read Rat) = .ok r := hr
          rw [hs, readScalar_default h hs] at hr
          have hr : bounded most (0 + 0 * (total : Rat)) = .ok r := hr
          rw [Rat.zero_mul, Rat.add_zero] at hr
          unfold bounded at hr
          split at hr
          next => cases hr; rfl
          next => cases hr
  have go : ∀ (sums : Array Int) (l : List Nat) (d : Rat), (l.foldlM (init := (0 : Rat)) fun sum k => do
      if sums[k]! = 0 then return sum
      bounded most (sum + (← readScalar (← v.region k).toList instance_.toList most) * sums[k]!) : Read Rat) = .ok d → d = 0 := by
    intro sums l
    induction l with
    | nil => intro d hl; cases hl; rfl
    | cons k l ih =>
      intro d hl
      rw [List.foldlM_cons] at hl
      cases hr : (do
          if sums[k]! = 0 then return (0 : Rat)
          bounded most (0 + (← readScalar (← v.region k).toList instance_.toList most) * sums[k]!) : Read Rat) with
      | error e => rw [hr] at hl; cases hl
      | ok r =>
        rw [hr] at hl
        cases step _ k r hr
        exact ih d hl
  cases hr : v.row outer inner with
  | error e => rw [hr] at hd; cases hd
  | ok row =>
    rw [hr] at hd
    cases hs : (row.foldlM (init := Array.replicate v.regions.regionCount (0 : Int)) fun sums (k, d) =>
        if k < sums.size then .ok (sums.modify k (· + d)) else throw "no such region in an item variation store" : Read (Array Int)) with
    | error e =>
      have hd : (do
        let sums ← (row.foldlM (init := Array.replicate v.regions.regionCount (0 : Int)) fun sums (k, d) =>
          if k < sums.size then .ok (sums.modify k (· + d)) else throw "no such region in an item variation store" : Read (Array Int))
        (List.range sums.size).foldlM (init := (0 : Rat)) fun sum k => do
          if sums[k]! = 0 then return sum
          bounded most (sum + (← readScalar (← v.region k).toList instance_.toList most) * sums[k]!) : Read Rat) = .ok d := hd
      rw [hs] at hd
      cases hd
    | ok sums =>
      have hd : (do
        let sums ← (row.foldlM (init := Array.replicate v.regions.regionCount (0 : Int)) fun sums (k, d) =>
          if k < sums.size then .ok (sums.modify k (· + d)) else throw "no such region in an item variation store" : Read (Array Int))
        (List.range sums.size).foldlM (init := (0 : Rat)) fun sum k => do
          if sums[k]! = 0 then return sum
          bounded most (sum + (← readScalar (← v.region k).toList instance_.toList most) * sums[k]!) : Read Rat) = .ok d := hd
      rw [hs] at hd
      exact go sums _ d hd

end ItemVariations

/-! ## Maps to the rows of a store -/

namespace DeltaSetIndexMap

/-- How the entries are stored, how many there are, and their bytes. -/
def entries : DeltaSetIndexMap → Nat × Nat × Elems Nat
  | format0 m => (m.entryFormat, m.mapCount, m.mapData)
  | format1 m => (m.entryFormat, m.mapCount, m.mapData)

/-- The two numbers of the row that a value uses. An index beyond the end uses the last entry.
[`hvar#processing/5`, `hvar#table-formats/4`, `otvarcommonformats#associating-target-items-to-variation-data/2,11,12,17-23,25,27,29,31`, `vvar#table-formats/4`] -/
def get (m : DeltaSetIndexMap) (index : Nat) : Read (Nat × Nat) := do
  let (entryFormat, mapCount, mapData) := m.entries
  if mapCount = 0 then throw "an empty delta-set index map"
  let index := min index (mapCount - 1)
  let size := entrySize entryFormat
  let mut entry := 0
  for k in [0:size] do entry := entry * 0x100 + (← mapData.get (index * size + k))
  let bits := (entryFormat &&& EntryFormat.INNER_INDEX_BIT_COUNT_MASK) + 1
  return (entry / 2 ^ bits, entry % 2 ^ bits)

end DeltaSetIndexMap

end Fonts
