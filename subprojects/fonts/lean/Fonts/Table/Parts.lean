import Fonts.Gen.Numbers

/-!
# Parts of structures that the tables of the standard do not say

How long some arrays are, and elements whose bytes depend on other fields. `spec-data/opentype/` names them, and the structures in
`Fonts.Gen` have them.
-/

namespace Fonts

/-- The deltas of an item, in the order of the regions. The first ones have more bytes than the others. -/
structure DeltaSet where
  deltaData : Array Int
  /-- How many of them are the longer ones, and how many bytes the others have. -/
  words : Nat
  bytes : Nat
deriving Inhabited

namespace DeltaSet

/-- How a row is stored: `wordDeltaCount` has the number of the longer deltas, and in its highest bit whether both
kinds are twice as long.
[`otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/8,10-12,19-25`, `otvarcommonformats/DeltaSet record/1`] -/
def shape (wordDeltaCount regionIndexCount : Nat) : Shape DeltaSet :=
  let long := has wordDeltaCount WordDeltaCount.LONG_WORDS
  let words := wordDeltaCount &&& WordDeltaCount.WORD_DELTA_COUNT_MASK
  let unit := if long then 2 else 1
  { size := (regionIndexCount + words) * unit
    read bytes offset := (DeltaSet.mk · words unit) <$> (Array.range regionIndexCount).mapM fun k =>
      if k < words then
        if long then bytes.i32 (offset + 4 * k) else bytes.i16 (offset + 2 * k)
      else if long then bytes.i16 (offset + 2 * (words + k)) else bytes.i8 (offset + words + k) }

/-- The row of the standard's table. -/
def layouts : List Layout :=
  [{ page := "otvarcommonformats", caption := "DeltaSet record", name := "DeltaSet",
     rows := [("int16 and int8 or int32 and int16", "deltaData[regionIndexCount]")] }]

def tree (x : DeltaSet) : Tree := .fields "DeltaSet" [("deltaData", .list x.deltaData.size 0 fun k =>
  let size := if k < x.words then 2 * x.bytes else x.bytes
  .ok (.number s!"int{8 * size}" size x.deltaData[k]!))]

end DeltaSet

/-- How many bytes an entry of a map has. -/
def entrySize (entryFormat : Nat) : Nat := (entryFormat &&& EntryFormat.MAP_ENTRY_SIZE_MASK) / 0x10 + 1

/-- Where the deltas of a glyph are, and how it is stored: half of it, in the short format. -/
structure GlyphVariationOffset where
  offset : Nat
  long : Bool
deriving Inhabited

/-- How such an offset is stored: bit 0 of the flags says that it is long.
[`gvar#gvar-header/2,3`] -/
def GlyphVariationOffset.shape (flags : Nat) : Shape GlyphVariationOffset :=
  if flags % 2 = 1 then Offset32.map (⟨·, true⟩) else Offset16.map (⟨2 * ·, false⟩)

/-- What is stored. -/
def GlyphVariationOffset.tree (o : GlyphVariationOffset) : Tree :=
  if o.long then .number "Offset32" 4 o.offset else .number "Offset16" 2 (o.offset / 2 : Nat)

end Fonts

namespace Fonts.Common

/-- How many `uint16` a `Device` table has after its first fields: as many as the bits of a number for each size need.
[`chapter2#device-and-variationindex-tables/31,32`] -/
def deltaWords (startSize endSize deltaFormat : Nat) : Nat :=
  if 1 ≤ deltaFormat ∧ deltaFormat ≤ 3 then ((endSize + 1 - startSize) * 2 ^ deltaFormat + 15) / 16 else 0

end Fonts.Common

namespace Fonts.Cmap

/-- How many `SubHeader` records there are: the keys are 8 times their index, and the largest one names the last of them. -/
def subHeaderCount (keys : Elems Nat) : Nat :=
  (List.range keys.count).foldl (init := 0) fun n k => max n ((keys.get k).toOption.getD 0 / 8 + 1)

end Fonts.Cmap
