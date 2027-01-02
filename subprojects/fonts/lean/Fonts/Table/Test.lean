import Fonts.FileTest
import Fonts.Gen.Base
import Fonts.Table.Bitmap
import Fonts.Gen.Cmap
import Fonts.Gen.Colr
import Fonts.Gen.Gdef
import Fonts.Gen.Gpos
import Fonts.Gen.Gsub
import Fonts.Table.Merg
import Fonts.Gen.Name
import Fonts.Gen.Stat

/-!
# Small tables, in the kernel

The suites of `subprojects/fonts/crates/fonts-check` compare the structures with the standard's own tables and examples. Here is what
these do not say: where an offset counts from when the standard's example ends before its target, how much an array has at its limits,
and what is refused.
-/

namespace Fonts.TableTest

open Fonts.Bitmap Fonts.FileTest Fonts.Merg

/-- spec 064 FR1: the corrections of a Device table are numbers of 2, 4 or 8 bits with a sign, the first one in the highest bits, and
as many as there are sizes. The table has the words that they need, the last one filled up. A size outside of them has none. -/
theorem corrections_of_device_tables :
    let table (numbers : List Int) := do
      let .device d ← Common.DeviceTable.read (window (words numbers)) | throw "no Device table"
      let sizes := (List.range (d.endSize + 1 - d.startSize)).map (d.startSize + ·)
      return (d.deltaValue.count, ← sizes.mapM d.delta, ← [d.startSize - 1, d.startSize, d.endSize, d.endSize + 1].mapM d.delta)
    -- 01 00 11 10 01 01 00 00, 01
    (table [11, 19, 1, 0x4E50, 0x4000]).toOption = some (2, [1, 0, -1, -2, 1, 1, 0, 0, 1], [0, 1, 1, 0]) ∧
    (table [11, 18, 1, 0x4E52]).toOption = some (1, [1, 0, -1, -2, 1, 1, 0, -2], [0, 1, -2, 0]) ∧
    (table [12, 16, 2, 0x187F, 0x2000]).toOption = some (2, [1, -8, 7, -1, 2], [0, 1, 2, 0]) ∧
    (table [9, 11, 3, 0x7F80, 0xFF00]).toOption = some (2, [127, -128, -1], [0, 127, -1, 0]) ∧
    -- a word too few, and no size at all
    fault (table [11, 19, 1, 0x4E50]) = some (.broken "an array reaches beyond the end") ∧
    ((table [12, 11, 1]).toOption.map (·.2.1)) = some [] ∧
    fault (table [11, 12, 4, 0]) = some (.broken "an unknown format of a Device table") ∧
    fault (table [11, 12, 0x8000]) = some (.broken "no Device table") := by
  decide +kernel

/-- spec 064 FR1: the offsets of a script and of a language count from the start of the table that has their records, not from the
records: here two scripts, the second with a language of its own and without a default. -/
theorem offsets_of_records :
    let list := words [2] ++ long (Tag.of "DFLT").code ++ words [14] ++ long (Tag.of "latn").code ++ words [24] ++
      words [4, 0] ++ words [0, 7, 0] ++
      words [0, 1] ++ long (Tag.of "ROM ").code ++ words [10] ++ words [0, 8, 1, 5]
    let script (k : Nat) := do
      let r ← (← Common.ScriptList.read (window list)).scriptRecords.get k
      return (toString r.scriptTag, ← r.scriptOffset.get)
    let default (k : Nat) := do return (← (← script k).2.defaultLangSysOffset.get?).map Common.LangSys.requiredFeatureIndex
    let language := do
      let l ← (← script 1).2.langSysRecords.get 0
      let system ← l.langSysOffset.get
      return (toString l.langSysTag, system.requiredFeatureIndex, (← system.featureIndices.toArray).toList)
    ((List.range 2).map fun k => (script k).toOption.map (·.1)) = [some "DFLT", some "latn"] ∧
    (default 0).toOption = some (some 7) ∧ (default 1).toOption = some none ∧
    language.toOption = some ("ROM ", 8, [5]) := by
  decide +kernel

/-- spec 064 FR1: the strings of `name` are in its storage, wherever that is. A font whose storage begins beyond the end of the table
has names without strings, and a string that ends beyond it is a fault, too. -/
theorem strings_of_a_name_table :
    let read (storage offset length : Int) := do
      let t ← Name.NamingTable.read (window (words [0, 1, storage, 3, 1, 0x409, 1, length, offset] ++ words [0x41, 0x42]))
      let r ← t.nameRecord.get 0
      return (r.nameID, (← (← r.stringOffset.bytes).sub 0 r.length).toByteArray.data.toList)
    (read 18 0 4).toOption = some (1, [0, 0x41, 0, 0x42]) ∧ (read 18 2 2).toOption = some (1, [0, 0x42]) ∧
    (read 16 4 2).toOption = some (1, [0, 0x42]) ∧ (read 99 0 0).toOption = some (1, []) ∧
    fault (read 18 2 4) = some (.broken "a part reaches beyond the end") ∧
    fault (read 99 1 1) = some (.broken "an offset points beyond the end") := by
  decide +kernel

/-- spec 064 FR1: where the images of the five formats of an index are in `EBDT` or `CBDT` ("Index Subtables"): between each two offsets, or
one after the other where all have one size. Two offsets that are the same leave no image, and the format of the images is that of the
subtable. -/
theorem places_of_images :
    let places (glyphs : Nat) (bytes : List UInt8) := do
      let t ← IndexSubtable.read (glyphs + 1) (window bytes)
      (List.range (t.imageCount glyphs)).mapM fun k => do
        let i ← t.image glyphs k
        return (i.format, i.offset, i.size)
    let header (format : Int) := words [format, 17] ++ long 1000
    let metrics : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]
    let subtable (format : Int) (bytes : List UInt8) := places 3 (header format ++ bytes)
    (subtable 1 (long 0 ++ long 5 ++ long 5 ++ long 12)).toOption = some [(17, 1000, 5), (17, 1005, 0), (17, 1005, 7)] ∧
    (subtable 2 (long 6 ++ metrics)).toOption = some [(17, 1000, 6), (17, 1006, 6), (17, 1012, 6)] ∧
    (subtable 3 (words [0, 5, 5, 12])).toOption = some [(17, 1000, 5), (17, 1005, 0), (17, 1005, 7)] ∧
    -- glyphs 4 and 9 of the range, and one more pair that ends it
    (subtable 4 (long 2 ++ words [4, 0, 9, 5, 0, 12])).toOption = some [(17, 1000, 5), (17, 1005, 7)] ∧
    (subtable 5 (long 6 ++ metrics ++ long 2 ++ words [4, 9])).toOption = some [(17, 1000, 6), (17, 1006, 6)] ∧
    fault (subtable 1 (long 0 ++ long 5 ++ long 4 ++ long 12)) = some (.broken "the offsets of images are not in order") ∧
    fault (subtable 6 []) = some (.broken "an unknown format of IndexSubtable") := by
  decide +kernel

/-- spec 064 FR1: the example of `MERG`: an accent between an e and an f that have to be merged ("Grouping of glyphs"). The accent is
grouped with the e and subordinate to it, so the f is asked for with the e. The same run from right to left has other flags, and a glyph
whose class has no entries is alone. -/
theorem groups_of_glyphs :
    let entry (first second : Nat) : Nat := match first, second with
      -- e, accent, f
      | 0, 1 => MergeEntryFlag.GROUP_LTR ||| MergeEntryFlag.SECOND_IS_SUBORDINATE_LTR ||| MergeEntryFlag.GROUP_RTL
      | 0, 2 => MergeEntryFlag.MERGE_LTR
      | _, _ => 0
    let groups (isRightToLeft : Bool) (run : List Nat) :=
      (mergeGroups 3 (fun a b => .of (entry a b) isRightToLeft) run).map fun g => (g.size, g.mergeRequired, g.mergeClass)
    groups false [0, 1, 2] = [(3, true, 2)] ∧ groups false [0, 1] = [(2, false, 0)] ∧ groups false [2, 0, 2, 2] = [(1, false, 2), (2, true, 2), (1, false, 2)] ∧
    groups true [0, 1, 2] = [(2, false, 1), (1, false, 2)] ∧ groups true [0, 2] = [(1, false, 0), (1, false, 2)] ∧
    groups false [0, 3, 0, 2] = [(1, false, 0), (1, false, 3), (2, true, 2)] ∧ groups false [] = [] := by
  decide +kernel

/-- spec 064 FR1, FR10: the records of an array begin as far from each other as the font says, unless that is less than they are
long. Where there are none, any size will do. -/
theorem sizes_that_the_font_says :
    let axes (size : Nat) (count : Nat := 2) := do
      let t ← Stat.DesignAxes.read count size (window (long (Tag.of "wght").code ++ words [256, 0, 9] ++ long (Tag.of "wdth").code ++ words [257, 1, 9]))
      return (← t.designAxes.toArray).toList.map fun a => (toString a.axisTag, a.axisNameID, a.axisOrdering)
    (axes 10).toOption = some [("wght", 256, 0), ("wdth", 257, 1)] ∧
    fault (axes 7) = some (.broken "an array with less room for a record than AxisRecord needs") ∧ (axes 0 0).toOption = some [] ∧
    fault (axes 11) = some (.broken "an array reaches beyond the end") := by
  decide +kernel

/-- What a reader makes of a table that begins with this format, and has much after it. -/
def withFormat {α : Type} (read : Bytes → Read α) (format : Nat) (isByte : Bool := false) : Option Fault :=
  fault (read (window ((if isByte then [.ofNat format] else words [format]) ++ List.replicate 40 0)))

/-- spec 064 FR10: every structure that has formats is refused in a format that nobody knows, by its name; and so is a lookup of
such a type. -/
theorem formats_that_are_refused :
    let unknown (name : String) : Option Fault := some (.broken s!"an unknown format of {name}")
    (∀ format ∈ [0, 3, 0x0100, 0xFFFF],
      withFormat (Common.Coverage.read ·) format = unknown "Coverage" ∧ withFormat (Common.ClassDef.read ·) format = unknown "ClassDef" ∧
      withFormat (Gsub.SingleSubst.read ·) format = unknown "SingleSubst" ∧ withFormat (Gpos.SinglePos.read ·) format = unknown "SinglePos" ∧
      withFormat (Gpos.PairPos.read ·) format = unknown "PairPos") ∧
    (∀ format ∈ [0, 2, 0x0100],
      withFormat (Gsub.MultipleSubst.read ·) format = unknown "MultipleSubst" ∧
      withFormat (Gsub.AlternateSubst.read ·) format = unknown "AlternateSubst" ∧
      withFormat (Gsub.LigatureSubst.read ·) format = unknown "LigatureSubst" ∧
      withFormat (Gsub.SubstExtension.read ·) format = unknown "SubstExtension" ∧
      withFormat (Gsub.ReverseChainSingleSubst.read ·) format = unknown "ReverseChainSingleSubst" ∧
      withFormat (Gpos.CursivePos.read ·) format = unknown "CursivePos" ∧
      withFormat (Gpos.MarkBasePos.read ·) format = unknown "MarkBasePos" ∧
      withFormat (Gpos.MarkLigPos.read ·) format = unknown "MarkLigPos" ∧
      withFormat (Gpos.MarkMarkPos.read ·) format = unknown "MarkMarkPos" ∧
      withFormat (Gpos.PosExtension.read ·) format = unknown "PosExtension" ∧
      withFormat (Common.Condition.read ·) format = unknown "Condition") ∧
    (∀ format ∈ [0, 4, 0x0100],
      withFormat (Common.SequenceContext.read ·) format = unknown "SequenceContext" ∧
      withFormat (Common.ChainedSequenceContext.read ·) format = unknown "ChainedSequenceContext" ∧
      withFormat (Gpos.Anchor.read ·) format = unknown "Anchor" ∧ withFormat (Gdef.CaretValue.read ·) format = unknown "CaretValue" ∧
      withFormat (Base.BaseCoord.read ·) format = unknown "BaseCoord") ∧
    (∀ format ∈ [0, 5], withFormat (Stat.AxisValueTable.read ·) format = unknown "AxisValueTable") ∧
    (∀ format ∈ [0, 6], withFormat (Bitmap.IndexSubtable.read 1 ·) format = unknown "IndexSubtable") ∧
    (∀ format ∈ [1, 3, 5, 7, 9, 11, 15], withFormat (Cmap.Subtable.read ·) format = unknown "Subtable") ∧
    (∀ format ∈ [0, 3], withFormat (Colr.ClipBox.read ·) format true = unknown "ClipBox") ∧
    (∀ format ∈ [0, 33], withFormat (Colr.Paint.read ·) format true = unknown "Paint") ∧
    (∀ type ∈ [0, 9], withFormat (Gsub.LookupSubtable.read type ·) 1 = some (.broken "an unknown lookupType of LookupSubtable")) ∧
    (∀ type ∈ [0, 10], withFormat (Gpos.LookupSubtable.read type ·) 1 = some (.broken "an unknown lookupType of LookupSubtable")) := by
  decide +kernel

/-- spec 064 FR1, FR10: an offset of 0 leads nowhere (`otff#data-types/45`). So nothing is there, and where the standard needs a table that
is a fault. -/
theorem null_offsets :
    let pos (offset : Int) := do
      let .format1 t ← Gpos.SinglePos.read (window (words [1, offset, 4, -7])) | throw "another format"
      return t
    ((pos 0 >>= (·.coverageOffset.get?)).toOption.map (·.isSome)) = some false ∧
    fault (pos 0 >>= (·.coverageOffset.get)) = some (.broken "no table where the standard has one") ∧
    fault (pos 9 >>= (·.coverageOffset.get?)) = some (.broken "an offset points beyond the end") ∧
    ((pos 0).toOption.bind (·.valueRecord.xAdvance)) = some (-7) := by
  decide +kernel

end Fonts.TableTest
