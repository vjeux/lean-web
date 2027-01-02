import Fonts.Gen.Common

/-!
# Corrections for sizes and instances, and what features say of themselves

What is done with a `Device` table and a `VariationIndex` table (`chapter2#device-and-variationindex-tables`), and the parameters of the
features `size` and `ss01` to `ss20`, which the pages of tags describe in prose. -/

namespace Fonts.Common

/-- By how many pixels the size `startSize + k` is corrected: a number of 2, 4 or 8 bits with a sign. The first ones are in the highest bits
of each `uint16`.
[`chapter2#device-and-variationindex-tables/14,26`, `chapter2#example-9-device-table/3`, `chapter2/DeltaFormat values/1-3`, `math#mathvaluerecord/17`] -/
def Device.correction (d : Device) (k : Nat) : Read Int := do
  let bits := 2 ^ d.deltaFormat
  let perWord := 16 / bits
  let word ← d.deltaValue.get (k / perWord)
  return Bytes.signed bits (word >>> (16 - bits * (k % perWord + 1)) % 2 ^ bits)

/-- By how many pixels a value is corrected at a size; the sizes with a correction are those from `startSize` to `endSize`.
[`base#example-7-basecoordformat3-table/4,5`, `chapter2#device-and-variationindex-tables/12,29,30`, `chapter2#example-9-device-table/2`, `gdef#example-6-caretvalueformat3-table/2`,
`gpos#example-14-valueformat-and-valuerecord/4`, `gpos#example-17-anchorformat3-table/3`, `math#mathvaluerecord/5`] -/
def Device.delta (d : Device) (size : Nat) : Read Int := do
  if size < d.startSize ∨ d.endSize < size then return 0
  d.correction (size - d.startSize)

/-- The table with its corrections. They have no bytes of their own. -/
def Device.fullTree (d : Device) : Tree := match d.tree with
  | .fields name all => .fields name (all ++ [("deltas", .list (d.endSize + 1 - d.startSize) 0 fun k => do
      return .number s!"int{2 ^ d.deltaFormat}" 0 (← d.correction k))])
  | tree => tree

/-- A correction of a value: the third field says which of the two tables it is, and what the first two are
(`chapter2#device-and-variationindex-tables/40`).
[`base#base-table-and-opentype-font-variations/26,27`, `chapter2#device-and-variationindex-tables/3,21-24,36,37`, `chapter2#opentype-layout-and-font-variations/10`,
`chapter2#table-organization/22,24`, `gdef#overview/62`, `gpos#gpos-table-and-opentype-font-variations/21`, `otvarcommonformats#associating-target-items-to-variation-data/10`] -/
inductive DeviceTable where
  | device (table : Device)
  | variationIndex (table : VariationIndex)
deriving Inhabited

namespace DeviceTable

def read (b : Bytes) (offset : Nat := 0) : Read DeviceTable := do
  let format ← b.u16 (offset + 4)
  if format = DeltaFormat.VARIATION_INDEX then return .variationIndex (← VariationIndex.read b offset)
  if 1 ≤ format ∧ format ≤ 3 then return .device (← Device.read b offset)
  throw "an unknown format of a Device table"

def tree : DeviceTable → Tree
  | .device t => t.fullTree
  | .variationIndex t => t.tree

end DeviceTable

/-- What the feature `size` says of itself, five numbers ("Tag: 'size'"): sizes are in tenths of a point. -/
structure SizeParams where
  designSize : Nat
  /-- The same for all fonts of a family that differ in their size alone. If it is 0, the fields after it say nothing
  (`features_pt#tag-size/28`). -/
  subfamilyIdentifier : Nat
  subfamilyNameID : Nat
  /-- The sizes that the font is for: larger than the first one, and up to the second one. -/
  rangeStart : Nat
  rangeEnd : Nat
deriving Inhabited

def SizeParams.read (b : Bytes) (offset : Nat := 0) : Read SizeParams :=
  return ⟨← b.u16 offset, ← b.u16 (offset + 2), ← b.u16 (offset + 4), ← b.u16 (offset + 6), ← b.u16 (offset + 8)⟩

/-- What a feature `ss01` to `ss20` says of itself, two numbers ("Tag: 'ss01' - 'ss20'"): a version, and the name for menus.
[`features_pt#tag-ss01---ss20/17`] -/
structure StylisticSetParams where
  version : Nat
  uiLabelNameID : Nat
deriving Inhabited

/-- [`features_pt#tag-ss01---ss20/14,15`] -/
def StylisticSetParams.read (b : Bytes) (offset : Nat := 0) : Read StylisticSetParams :=
  return ⟨← b.u16 offset, ← b.u16 (offset + 2)⟩

end Fonts.Common
