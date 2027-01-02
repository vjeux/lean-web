import Fonts.Table.Head
import Fonts.Table.Os2

/-!
# Small font files, in the kernel

Font files made of bytes, for all tests of the library, and tests of what finds the tables of a file and the metrics of its
glyphs. The kernel computes each answer from the bytes, so the theorems say that these functions are total and that a proof can
use them on a concrete font (spec 064 FR24).
-/

namespace Fonts.FileTest

/-! ## Files made of bytes -/

/-- Numbers of 16 bits as bytes. -/
def words (numbers : List Int) : List UInt8 :=
  numbers.flatMap fun n => let n := (n % 0x10000).toNat; [.ofNat (n / 0x100), .ofNat (n % 0x100)]

/-- A number of 32 bits as bytes. -/
def long (n : Nat) : List UInt8 := words [n / 0x10000, n % 0x10000]

/-- The bytes of a list, as a window. -/
def window (bytes : List UInt8) : Bytes := .ofFile ⟨bytes.toArray⟩

/-- What a table directory and its tables are, `start` bytes after the beginning of the file. The checksums are 0. -/
def directory (start version : Nat) (tables : List (String × List UInt8)) : List UInt8 :=
  let start := start + 12 + 16 * tables.length
  let (records, data) := tables.foldl (init := (([] : List UInt8), ([] : List UInt8))) fun (records, data) (tag, table) =>
    (records ++ long (Tag.of tag).code ++ long 0 ++ long (start + data.length) ++ long table.length, data ++ table)
  long version ++ words [tables.length, 0, 0, 0] ++ records ++ data

/-- A font file with some tables, after its version. -/
def fontFile (version : Nat) (tables : List (String × List UInt8)) : ByteArray := ⟨(directory 0 version tables).toArray⟩

/-- A table `head` with so many units per em, for a box as wide as `xMax`. -/
def headTable (unitsPerEm xMax : Int) : List UInt8 :=
  words [1, 0, 0, 0, 0, 0, 0x5F0F, 0x3CF5, 0, unitsPerEm, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, xMax, 200, 0, 8, 2, 0, 0]

/-- A table `hhea` or `vhea` that counts so many advances. -/
def metricsHeader (count : Int) : List UInt8 := words [1, 0, 800, -200, 0, 500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, count]

/-- A table `fvar` with so many axes, each from 0 to 100, whose default is 0. -/
def axes (count : Nat) : List UInt8 :=
  words [1, 0, 16, 2, count, 20, 0, 4 + 4 * count] ++
    (List.replicate count (long (Tag.of "wght").code ++ words [0, 0, 0, 0, 100, 0, 0, 0])).flatten

/-- What a reader refuses, and why. -/
def fault {α : Type} : Read α → Option Fault
  | .ok _ => none
  | .error e => some e

/-! ## Files -/

/-- spec 064 FR1: a font is found in a file by itself, and by its number in a collection of either version, the second of which says where
its signature is. A table is found by its tag, and one that is not all in the file is a fault. -/
theorem files_and_collections :
    let table (r : Read Font) (tag : String) : Read (Option (List UInt8)) := do
      return (← (← r).table? (.of tag)).map (·.toByteArray.data.toList)
    let one := fontFile 0x00010000 [("aaaa", [1, 2]), ("bbbb", [3]), ("bbbb", [4])]
    let two (version : Int) :=
      let signature := if version = 2 then long 0 ++ long 0 ++ long 0 else []
      let start := 20 + signature.length
      (⟨(long (Tag.of "ttcf").code ++ words [version, 0] ++ long 2 ++ long start ++ long (start + 29) ++ signature ++
        directory start 0x00010000 [("aaaa", [1])] ++ directory (start + 29) (Tag.of "OTTO").code [("aaaa", [2])]).toArray⟩ : ByteArray)
    (table (Font.ofFile one) "aaaa").toOption = some (some [1, 2]) ∧
    -- of two with one tag it is the first
    (table (Font.ofFile one) "bbbb").toOption = some (some [3]) ∧ (table (Font.ofFile one) "cccc").toOption = some none ∧
    fault (Font.ofFile one 1) = some (.broken "no font with this index") ∧
    (∀ version ∈ [1, 2], (table (Font.ofFile (two version)) "aaaa").toOption = some (some [1]) ∧
      (table (Font.ofFile (two version) 1) "aaaa").toOption = some (some [2]) ∧
      ((Font.ofFile (two version) 1).toOption.map (·.sfntVersion)) = some (Tag.of "OTTO").code ∧
      fault (Font.ofFile (two version) 2) = some (.broken "no font with this index")) ∧
    fault (Font.ofFile (two 3)) = some (.version "TTCHeader") ∧
    fault (table (Font.ofFile (one.extract 0 (one.size - 1))) "bbbb") = none ∧
    fault (table (Font.ofFile (one.extract 0 (one.size - 2))) "bbbb") =
      some (.broken "the table bbbb reaches beyond the end of the file") ∧
    fault (Font.ofFile (one.extract 0 40)) = some (.broken "an array reaches beyond the end") ∧
    fault (Font.ofFile .empty) = some (.broken "a read beyond the end") := by
  decide +kernel

/-- spec 064 FR1: a checksum is the sum of a table's numbers of 32 bits, as if zeros filled the last one ("Calculating
Checksums"). -/
theorem checksums_of_tables :
    checksum (window [0, 0, 0, 1, 0, 0, 0, 2]) = 3 ∧ checksum (window [0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 2]) = 1 ∧
    checksum (window [0, 0, 0, 1, 0x80]) = 0x80000001 ∧ checksum .empty = 0 := by
  decide +kernel

/-- A font whose tables begin with these versions, each as two numbers. -/
def versioned (sfnt : Nat) (head maxp hhea vhea : List Int) (unitsPerEm : Int := 1000) : ByteArray :=
  fontFile sfnt [
    ("head", words head ++ (headTable unitsPerEm 100).drop 4), ("hhea", words hhea ++ (metricsHeader 1).drop 4),
    ("maxp", words (maxp ++ [7])), ("vhea", words vhea ++ (metricsHeader 1).drop 4)]

/-- A number of each of those tables. -/
def numbers (data : ByteArray) : Read (List Nat) := do
  let f ← Font.ofFile data
  return [(← f.head).unitsPerEm, ← f.numGlyphs, (← f.hhea).numberOfHMetrics, ((← f.vhea?).map (·.numOfLongVerMetrics)).getD 0]

/-- spec 064 FR1: a table with another minor version is read, and a font says one of three versions of itself. -/
theorem versions_that_are_read :
    (∀ sfnt ∈ [0x00010000, (Tag.of "OTTO").code, (Tag.of "true").code],
      (numbers (versioned sfnt [1, 0] [0, 0x5000] [1, 0] [1, 0x1000])).toOption = some [1000, 7, 1, 1]) ∧
    (numbers (versioned 0x00010000 [1, 9] [1, 9] [1, 9] [1, 9])).toOption = some [1000, 7, 1, 1] := by
  decide +kernel

/-- spec 064 FR1: a table with a major version that is not known is not read. For one that a font has to have that is a fault, and one that
it can do without counts as missing (`otff#table-version-numbers/28,29`). A font without units for its em is refused. -/
theorem versions_that_are_refused :
    fault (numbers (versioned 0x00020000 [1, 0] [1, 0] [1, 0] [1, 0])) = some (.broken "an unknown version of a font") ∧
    fault (numbers (versioned 0x00010000 [2, 0] [1, 0] [1, 0] [1, 0])) = some (.version "Head") ∧
    fault (numbers (versioned 0x00010000 [1, 0] [2, 0] [1, 0] [1, 0])) = some (.version "MaxpBase") ∧
    fault (numbers (versioned 0x00010000 [1, 0] [1, 0] [0, 0] [1, 0])) = some (.version "Hhea") ∧
    (numbers (versioned 0x00010000 [1, 0] [1, 0] [1, 0] [2, 0])).toOption = some [1000, 7, 1, 0] ∧
    fault (numbers (versioned 0x00010000 [1, 0] [1, 0] [1, 0] [1, 0] 0)) = some (.broken "a font without units for its em") := by
  decide +kernel

/-- spec 064 FR10: what lies beyond the end of some bytes or of an array is a fault, and never a zero. -/
theorem reads_beyond_the_end :
    let b := window [1, 2, 3]
    (b.u16 1).toOption = some 0x0203 ∧ fault (b.u16 2) = some (.broken "a read beyond the end") ∧
    ((b.sub 1 2).toOption.map (·.size)) = some 2 ∧ fault (b.sub 1 3) = some (.broken "a part reaches beyond the end") ∧
    ((b.drop 3).toOption.map (·.size)) = some 0 ∧ fault (b.drop 4) = some (.broken "an offset points beyond the end") ∧
    fault (Elems.of uint8 b 1 3) = some (.broken "an array reaches beyond the end") ∧
    (Elems.of uint8 b 1 2 >>= (·.get 1)).toOption = some 3 ∧
    fault (Elems.of uint8 b 1 2 >>= (·.get 2)) = some (.broken "an index beyond the end of an array") := by
  decide +kernel

/-! ## Metrics -/

/-- spec 064 FR1, FR14: each version of `OS/2` has the fields of the one before it and some more, and one of version 0 can end
before the metrics of lines. -/
theorem versions_of_os2 :
    let table (version size : Nat) : List UInt8 :=
      (words [version, 501, 400] ++ List.replicate 62 0 ++ words [700, -200, 90, 800, 300] ++ long 1 ++ long 2 ++
        words [450, 650, 0, 32, 3] ++ words [120, 1440]).take size
    let read (version size : Nat) := do
      let t ← Os2.read (window (table version size))
      return [some t.base.xAvgCharWidth, t.typo?.map (·.sTypoAscender), t.codePages?.map fun p => (p.ulCodePageRange2 : Int),
        t.heights?.map (·.sCapHeight), t.opticalSizes?.map fun p => (p.usUpperOpticalPointSize : Int)]
    (read 0 68).toOption = some [some 501, none, none, none, none] ∧
    (read 0 78).toOption = some [some 501, some 700, none, none, none] ∧
    (read 1 86).toOption = some [some 501, some 700, some 2, none, none] ∧
    (∀ version ∈ [2, 3, 4], (read version 96).toOption = some [some 501, some 700, some 2, some 650, none]) ∧
    (∀ version ∈ [5, 6], (read version 100).toOption = some [some 501, some 700, some 2, some 650, some 1440]) ∧
    fault (read 0 67) = some (.broken "a read beyond the end") ∧ fault (read 1 78) = some (.broken "a read beyond the end") ∧
    fault (read 5 96) = some (.broken "a read beyond the end") := by
  decide +kernel

/-- spec 064 FR14: the origins in the standard's example of `VORG`: three of their own, and the default for all other glyphs. -/
theorem vertical_origins :
    (do let t ← Vorg.read (window (words [1, 0, 880, 3, 10, 889, 12, 861, 13, 849]))
        return (t.defaultVertOriginY, (← t.vertOriginYMetrics.toArray).toList.map fun r => (r.glyphIndex, r.vertOriginY)) :
      Read (Int × List (Nat × Int))).toOption = some (880, [(10, 889), (12, 861), (13, 849)]) := by
  decide +kernel

/-- spec 064 FR14: the numbers in the standard's example of `vhea`, which is of version 1.1. -/
theorem vertical_header_of_the_standard :
    (do let t ← Vhea.read (window (words [1, 0x1000, 1024, -1024, 0, 2079, -342, -333, 2036, 0, 1, 0, 0, 0, 0, 0, 0, 258]))
        return ([t.vertTypoAscender, t.vertTypoDescender, t.vertTypoLineGap, t.advanceHeightMax, t.minTopSideBearing,
          t.minBottomSideBearing, t.yMaxExtent, t.caretSlopeRise, t.caretSlopeRun, t.caretOffset], t.numOfLongVerMetrics) :
      Read (List Int × Nat)).toOption = some ([1024, -1024, 0, 2079, -342, -333, 2036, 0, 1, 0], 258) := by
  decide +kernel

/-- spec 064 FR14: the glyphs after the ones with an advance of their own have the last of those, and a bearing. `vhea` and `vmtx`
say the same of heights. -/
theorem metrics_of_glyphs :
    let font (count glyphs : Int) := fontFile 0x00010000 [
      ("hhea", metricsHeader count), ("hmtx", words [500, 10, 600, -20, 30]),
      ("maxp", words [0, 0x5000, glyphs]), ("vhea", metricsHeader count), ("vmtx", words [900, 1, 1000, -2, 3])]
    let all (count glyphs : Int) (vertical : Bool) : Read (List (Nat × Int)) := do
      let f ← Font.ofFile (font count glyphs)
      let some m ← (if vertical then f.verticalMetrics? else some <$> f.horizontalMetrics) | throw "no metrics"
      (List.range glyphs.toNat).mapM fun g => do let r ← m.get g; return (r.advance, r.bearing)
    (all 2 3 false).toOption = some [(500, 10), (600, -20), (600, 30)] ∧
    (all 2 3 true).toOption = some [(900, 1), (1000, -2), (1000, 3)] ∧
    (all 1 4 false).toOption = some [(500, 10), (500, 600), (500, -20), (500, 30)] ∧
    fault (all 2 4 false) = some (.broken "an array reaches beyond the end") ∧
    fault (all 0 1 false) = some (.broken "metrics without an advance") := by
  decide +kernel

end Fonts.FileTest
