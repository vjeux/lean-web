import Fonts.Woff.One
import Fonts.Woff.Two
import Fonts.Woff.Metadata
import Fonts.TrueType.Test

/-!
# Tests of WOFF 1.0 and WOFF 2.0

Small fonts that go into a file and come back, and files that have to be refused. The compressors here store: what they write is a stream that every decoder has to read.
-/

namespace Fonts.Woff.Test

open Fonts.FileTest

/-- A stream of zlib with one block that is stored. -/
def zlibOf (data : ByteArray) : ByteArray :=
  let n := data.size
  let (a, b) := data.toList.foldl (fun ((a, b) : Nat × Nat) x => let a := (a + x.toNat) % 65521; (a, (b + a) % 65521)) (1, 0)
  put32 (⟨#[0x78, 0x01, 0x01, .ofNat n, .ofNat (n / 0x100), .ofNat (0xFFFF - n), .ofNat ((0xFFFF - n) / 0x100)]⟩ ++ data) (b * 0x10000 + a)

/-- A stream of Brotli with one block that is not compressed: a window of 16 bits, four nibbles for the length, the bit for that, and an empty last block. -/
def brotliOf (data : ByteArray) : ByteArray :=
  if data.size = 0 then ⟨#[0x06]⟩
  else
    -- WBITS 0, ISLAST 0, MNIBBLES 0 0, MLEN - 1 in 16 bits, ISUNCOMPRESSED 1
    let head := (data.size - 1) * 16 + 2 ^ 20
    ⟨#[.ofNat head, .ofNat (head / 0x100), .ofNat (head / 0x10000)]⟩ ++ data ++ ⟨#[0x03]⟩

/-- A font that a tool would take: its tables are in the order of their tags with nothing between them, and the checksums are right. -/
def tidy (font : ByteArray) : ByteArray :=
  match Font.ofFile font with
  | .error _ => .empty
  | .ok f =>
    let tables := f.tables.toList.filterMap fun r => match f.file.sub r.offset r.length with
      | .ok b => some { tag := r.tableTag, data := b.toByteArray, checksum := checksumOf r.tableTag b.toByteArray : Table }
      | .error _ => none
    Two.fontWith f.sfntVersion tables

def triangles : ByteArray := tidy TrueType.Test.triangles

/-- spec 064 FR12: a font that goes into a WOFF file comes back bit by bit, with its metadata and its private data. -/
def one_comes_back : Bool :=
  let more : ByteArray := "<metadata version=\"1.0\"/>".toUTF8
  let own : ByteArray := ⟨#[1, 2, 3]⟩
  (One.pack zlibOf triangles (some more) (some own) >>= One.unpack).toOption.any fun u => u.font == triangles && u.metadata? == some more && u.private? == some own

#guard triangles.size = 392
#guard one_comes_back

/-- A file with the length that it has. -/
def sized (file : ByteArray) : ByteArray := file.extract 0 8 ++ put32 .empty file.size ++ file.extract 12 file.size

/-- spec 064 FR12: a WOFF file with one byte that is another one is refused wherever the text says so: the signature, the length, the reserved field, the size of the font, a null byte that fills up, a byte behind
the end, and the data of a table that is compressed; so is one whose last table is not filled up; and a font whose checksum is wrong goes into no file. -/
def files_that_are_refused : Bool :=
  match One.pack zlibOf triangles with
  | .error _ => false
  | .ok file =>
    let with_ (k : Nat) : ByteArray := file.set! k (file[k]! + 1)
    [0, 11, 14, 19].all (fun k => (One.unpack (with_ k)).toOption.isNone) && (One.unpack (file.push 0)).toOption.isNone && (One.unpack (file.extract 0 (file.size - 1))).toOption.isNone &&
      (One.unpack (sized file)).toOption.isSome && [1, 2].all (fun k => (One.unpack (sized (file.extract 0 (file.size - k)))).toOption.isNone) &&
      (One.pack zlibOf (triangles.set! 100 (triangles[100]! + 1))).toOption.isNone && (One.unpack file).toOption.isSome

#guard files_that_are_refused

/-- A file with so many null bytes behind it, which its length counts. -/
def withZeros (file : ByteArray) (count : Nat) : ByteArray := sized (file ++ (List.replicate count (0 : UInt8)).toByteArray)

/-- spec 064 FR12: private data end where the file ends, so one null byte behind them is too many (WOFF 1.0 §8, WOFF 2.0 §7). Metadata at the end of a file can be filled up to a multiple of four, and no
further. -/
def ends_of_files : Bool :=
  let more : ByteArray := "<metadata version=\"1.0\" />".toUTF8
  let own : ByteArray := ⟨#[1, 2, 3]⟩
  let one (metadata? private? : Option ByteArray) := ((One.pack zlibOf triangles metadata? private?).toOption.getD .empty, fun file => (One.unpack file).toOption.isSome)
  let two (metadata? private? : Option ByteArray) := ((Two.pack brotliOf triangles metadata? private?).toOption.getD .empty, fun file => (Two.unpack file).toOption.isSome)
  [one none (some own), one (some more) (some own), two none (some own), two (some more) (some own)].all (fun (file, isRead) => isRead file && !isRead (withZeros file 1)) &&
    [one (some more) none, two (some more) none].all fun (file, isRead) =>
      let room := round4 file.size - file.size
      0 < room && isRead (withZeros file room) && !isRead (withZeros file (room + 1))

#guard ends_of_files

/-- spec 064 FR12: the bytes that fill up a block are null ones, and a file with another one is refused, unless whoever reads it does as the decoder of the browsers does; more than three are too many for that one, too. -/
def blocks_that_are_filled_up : Bool :=
  let file := (Two.pack brotliOf triangles).toOption.getD .empty
  -- the metadata fill the file up to a number that is no multiple of four, or one byte does
  let short := if file.size % 4 = 0 then (Two.pack brotliOf triangles (some ⟨#[1, 2, 3]⟩)).toOption.getD .empty else file
  let with_ (bytes : List UInt8) : ByteArray := sized (short ++ ⟨bytes.toArray⟩)
  let rest := round4 short.size - short.size
  let reads (file : ByteArray) (takesAny : Bool) : Bool := (Two.unpack file (takesAnyPadding := takesAny)).toOption.isSome
  0 < rest && [false, true].all (reads (with_ (List.replicate rest 0)) ·) && !reads (with_ (List.replicate rest 7)) false && reads (with_ (List.replicate rest 7)) true &&
  !reads (with_ (List.replicate (rest + 1) 7)) true

#guard blocks_that_are_filled_up

/-- The tables of the small font, and where one of them is. -/
def tables : List Table := match Font.ofFile triangles with
  | .error _ => []
  | .ok f => f.tables.toList.map fun r => { tag := r.tableTag, data := triangles.extract r.offset (r.offset + r.length), checksum := r.checksum }
def placeOf (tag : String) : Nat := ((Font.ofFile triangles).toOption.bind fun f => (f.tables.find? (·.tableTag = .of tag)).map (·.offset)).getD 0

/-- spec 064 FR12: a font that would not come back as it is goes into no file (WOFF 1.0 §5): one whose `head` has another checksum of the whole font, though that of the table is right, and one whose
directory is not in the order of the tags. A font with an empty table, which begins where the next one does, comes back whatever their tags are. -/
def fonts_that_are_refused : Bool :=
  let isTaken (font : ByteArray) : Bool := (One.pack zlibOf font).toOption.isSome
  let at_ := placeOf "head" + 11
  let swapped := triangles.extract 0 12 ++ triangles.extract 28 44 ++ triangles.extract 12 28 ++ triangles.extract 44 triangles.size
  let empty (tag : String) := Two.fontWith 0x00010000 ({ tag := .of tag, data := .empty, checksum := 0 } :: tables)
  isTaken triangles && !isTaken (triangles.set! at_ (triangles[at_]! + 1)) && !isTaken swapped &&
    ["aaaa", "zzzz"].all fun tag => (One.pack zlibOf (empty tag) >>= One.unpack).toOption.any (·.font == empty tag)

#guard fonts_that_are_refused

/-- The advances and the bearings of a font. -/
def metrics (font : ByteArray) : Option (List (Nat × Int)) := Except.toOption do
  let m ← (← Font.ofFile font).horizontalMetrics
  (List.range 3).mapM fun k => return ((← m.get k).advance, (← m.get k).bearing)

/-- What the glyphs of a font are. -/
def outlines (font : ByteArray) : List (Option (Outline Rat)) := (List.range 3).map (TrueType.Test.outline font [("wght", 50)])

/-- The bytes of a table of a font. -/
def tableOf (font : ByteArray) (tag : String) : Option ByteArray := ((Font.ofFile font).toOption.bind fun f => (f.table? (.of tag)).toOption.join).map (·.toByteArray)

/-- spec 064 FR12: a font that goes into a WOFF2 file comes back with the same glyphs and metrics, and with checksums that are right. Its glyphs are written as short as they were. -/
def two_comes_back : Bool :=
  (Two.pack brotliOf triangles >>= Two.unpack).toOption.any fun u =>
    outlines u.font = outlines triangles && metrics u.font = metrics triangles && (metrics triangles).isSome && tableOf u.font "glyf" == tableOf triangles "glyf" &&
      ((do let f ← Font.ofFile u.font; isWellFormed f (← TableDirectory.read f.file 0)) : Read Bool).toOption = some true && checksum (.ofFile u.font) = 0xB1B0AFBA

#guard two_comes_back

/-- The small font with a row of five points in the place of its triangle: their flags repeat, and the glyph has 21 bytes, so that the next one begins at no multiple of four. -/
def row : ByteArray :=
  let glyph : ByteArray := ⟨(words [1, 0, 0, 4, 0, 4, 0] ++ [0x31, 0x3B, 3, 1, 1, 1, 1, 0]).toArray⟩
  tidy (Two.fontWith 0x00010000 (tables.map fun t =>
    if t.tag = .of "glyf" then { t with data := glyph ++ t.data.extract 20 t.data.size }
    else if t.tag = .of "loca" then { t with data := ⟨(words [0, 0, 11, 25]).toArray⟩ } else t))

/-- spec 064 FR12: a glyph gets no longer than it was (WOFF 2.0 §5.1): flags that repeat are written once, and glyphs begin at even places. Else a font can get too long for short offsets. -/
def glyphs_stay_short : Bool :=
  (tableOf row "glyf").any (·.size = 50) && (Two.pack brotliOf row >>= Two.unpack).toOption.any fun u => ["glyf", "loca"].all fun tag => tableOf u.font tag == tableOf row tag

#guard glyphs_stay_short

/-- spec 064 FR12: `overlapSimpleBitmap` has a bit for each glyph and no more than whole bytes, here one for three glyphs (WOFF 2.0 §5.1), and the flag of the simple glyph comes back by it. Without such a
glyph it is not there. -/
def overlaps_come_back : Bool :=
  let at_ := placeOf "glyf" + 14
  let font := tidy (triangles.set! at_ (triangles[at_]! ||| 0x40))
  let glyphs (font : ByteArray) : Read TrueType.Glyphs := do
    let some g ← (← Font.ofFile font).glyphs? | throw "no glyphs"
    return g
  let written (font : ByteArray) : Option (Bool × Nat) := Except.toOption do
    let (data, _) ← Two.writeGlyf (← glyphs font) 3
    let (h, _) ← Two.readGlyf (.ofFile data)
    return (h.hasOverlaps, data.size - 36 - h.sizes.sum)
  let flag (font : ByteArray) : Option Bool := Except.toOption do
    let some g ← (← glyphs font).get 1 | throw "no glyph"
    match g.shape with
    | .simple s => return s.overlap
    | .composite _ => throw "no simple glyph"
  written font = some (true, 1) && written triangles = some (false, 0) && [font, triangles].all fun font =>
    ((Two.pack brotliOf font >>= Two.unpack).toOption.bind fun u => flag u.font) = flag font && (flag font).isSome

#guard overlaps_come_back

/-- spec 064 FR12: flags that repeat are written once with their number, at most 255 more at a time. -/
theorem flags_that_repeat :
    (Two.putFlags .empty (List.replicate 300 1)).toList = [9, 255, 9, 43] ∧ (Two.putFlags .empty [1, 2, 2, 2, 1]).toList = [1, 10, 2, 1] ∧ (Two.putFlags .empty []).toList = [] := by
  decide +kernel

/-- Two fonts in one file that share all tables but `head`. -/
def collection : ByteArray :=
  let head := tables.filter fun t => t.tag = .of "head"
  let own := List.range tables.length
  let other := own.map fun k => if (tables[k]!).tag = .of "head" then tables.length else k
  Two.collectionOf (tables ++ head) [{ flavor := 0x00010000, tables := own }, { flavor := 0x00010000, tables := other }]

/-- What the directory and the tables of a font add up to. -/
def sumOf (file : ByteArray) (index : Nat) : Option Nat := Except.toOption do
  let b := Bytes.ofFile file
  let some start := (← Font.directories b)[index]? | throw "no font with this index"
  let f ← Font.ofFile file index
  let sums ← f.tables.toList.mapM fun r => return checksum (← b.sub r.offset r.length)
  return (checksum (← b.sub start (12 + 16 * f.tables.size)) + sums.sum) % 0x100000000

/-- spec 064 FR12: a collection comes back with its two fonts in their order, each with its glyphs and with an adjustment of its own `head` (WOFF 2.0 §5), and with the tables that they share once. -/
def collection_comes_back : Bool :=
  (Two.packCollection brotliOf collection >>= Two.unpack).toOption.any fun u =>
    [0, 1].all (fun k => ((do
      let f ← Font.ofFile u.font k
      (List.range 3).mapM fun g => return (← f.outline #[] g)) : Read (List (Outline Rat))).toOption =
        ((do let f ← Font.ofFile triangles; (List.range 3).mapM fun g => return (← f.outline #[] g)) : Read (List (Outline Rat))).toOption && sumOf u.font k = some 0xB1B0AFBA) &&
      u.font.size ≤ collection.size + 8

#guard collection_comes_back

/-- spec 064 FR12: the three ways to write 506 (WOFF 2.0 §3.1), and the shortest ways to write a number. -/
theorem numbers_of_several_lengths :
    [[255, 253], [254, 0], [253, 1, 250]].map (fun b => (Two.read255 (.ofFile ⟨b.toArray⟩) 0).toOption.map (·.1)) = [some 506, some 506, some 506] ∧
    [0, 252, 253, 505, 506, 761, 762, 65535].all (fun n => (Two.read255 (.ofFile (Two.put255 .empty n)) 0).toOption = some (n, (Two.put255 .empty n).size)) = true ∧
    [0, 63, 127, 128, 16384, 0xFFFFFFFF].all (fun n => (Two.readBase128 (.ofFile (Two.putBase128 .empty n)) 0).toOption = some (n, (Two.putBase128 .empty n).size)) = true ∧
    -- a zero at the start, six bytes, and 2^32
    [[0x80, 0x3F], [0x81, 0x80, 0x80, 0x80, 0x80, 0x00], [0x90, 0x80, 0x80, 0x80, 0x00]].map (fun b => (Two.readBase128 (.ofFile ⟨b.toArray⟩) 0).toOption) = [none, none, none] := by
  decide +kernel

/-- spec 064 FR12: which text is shown (WOFF 1.0 §7, `conform-langselect`): the preferred language, then one that is accepted, then the one without a language, then the first; and metadata that is
not by its schema is not there. A language is looked up by BCP 47: for `en-US` a text in `en` is found, and for `fr` none in `fr-CA`. -/
def metadata_of_a_font : Bool :=
  let doc (texts : String) := s!"<?xml version='1.0' encoding='UTF-8'?>\n<metadata version=\"1.0\"><!-- a --><description>{texts}</description></metadata>"
  let shown (preferred : List String) (texts : String) : Option String := do
    let d ← (Metadata.childrenOf "description" (← Metadata.read (doc texts).toUTF8)).head?
    Metadata.textOf 10 (← Metadata.choose preferred (Metadata.childrenOf "text" d))
  let all := "<text xml:lang='de'>A &amp; <span dir='rtl'>B</span></text><text lang='fr-CA'>C</text><text xml:lang='en'>E</text><text>D</text>"
  [["FR-ca"], ["fr-CA-x-old"], ["nl", "de"], ["en-US"], ["*", "de-AT"], ["fr"], ["nl"], []].map (shown · all) =
      [some "C", some "C", some "A & B", some "E", some "A & B", some "D", some "D", some "D"] && shown ["nl"] "<text xml:lang='de'>&#x41;</text>" = some "A" &&
    -- no text, an element that is not known, a direction that there is none of, a tag that is not closed, an attribute that is there twice, and one that the element doesn't have
    ["", "<text><b/></text>", "<text dir='up'/>", "<text>", "<text dir='ltr' dir='ltr'/>", "<text a:b='c'/>"].map (shown [] ·) = [none, none, none, none, none, none] &&
    -- the declaration of a prefix is no attribute
    shown [] "<text xmlns:a='b'>A</text>" = some "A"

#guard metadata_of_a_font

/-- spec 064 FR12: the example of a lookup (RFC 4647 §3.4). -/
def languages_are_shortened : Bool :=
  Metadata.ranges "zh-Hant-CN-x-private1-private2" = ["zh-hant-cn-x-private1-private2", "zh-hant-cn-x-private1", "zh-hant-cn", "zh-hant", "zh"] && Metadata.ranges "*" = []

#guard languages_are_shortened

/-- spec 064 FR12: the format has one version, 1.0 (WOFF 1.0 §7, "metadata element"); and what somebody is told is the metadata's where they have the element, and that of `name` where they don't. -/
def what_is_told : Bool :=
  let read (s : String) : Option Xml.Node := Metadata.read s.toUTF8
  let m := read "<metadata version='1.0'><vendor name='V'/><license url='u'/><copyright><text>C</text></copyright></metadata>"
  m.isSome && (read "<metadata version='7'/>").isNone && (read "<metadata/>").isNone &&
    ["vendor", "license", "copyright", "trademark"].map (fun e => Metadata.told [] m e (some "N")) = [some "V", none, some "C", some "N"] && Metadata.told [] none "vendor" (some "N") = some "N"

#guard what_is_told

/-- spec 064 FR12: lines end with one character before anything else is read (XML §2.11): in an attribute that is one space, and in a CDATA section too it is a line feed. A carriage return that is written as a
reference stays one. -/
def ends_of_lines : Bool := match Xml.document? "<a b='x\r\ny\rz'>p\r\nq<![CDATA[r\r\ns\r]]>&#13;</a>" with
  | some (.element "a" [("b", "x y z")] [.text t]) => t = "p\nqr\ns\n\r"
  | _ => false

#guard ends_of_lines

end Fonts.Woff.Test
