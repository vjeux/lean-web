import Fonts.Gen.Sfnt

/-!
# Font files

An OpenType font file is a directory of tables, or a collection of such directories that share tables (`otff#`). A table is found by its
tag.

A file is what its bytes say, whatever its name is (`otff#filenames`). Names that end in .TTC and .OTC are for collections
(`otff#filenames/3`), the first for those with TrueType outlines and the second for those with `CFF ` or `CFF2`
(`otff#the-font-collection-file-structure/19,20`). -/

namespace Fonts

/-- What helps a binary search in a directory: 16 bytes for each record of the largest power of 2 that is not more than `numTables`, the
logarithm of that power, and the bytes of the records that are left.
[`otff#table-directory/11,13-16`, `otff/TableDirectory/3-5`] -/
def searchFields (numTables : Nat) : Nat × Nat × Nat :=
  let searchRange := 2 ^ numTables.log2 * 16
  (searchRange, numTables.log2, numTables * 16 - searchRange)

/-- One font of a file. -/
structure Font where
  file : Bytes
  sfntVersion : Nat
  tables : Array TableRecord

namespace Font

/-- The offsets of the table directories in a file: one for a font, and as many as there are fonts for a collection
(`otff#font-collections`, `otff#the-font-collection-file-structure`, `otff#ttc-header`). The header is at the beginning of the file, and
each font has a whole directory (`otff#the-font-collection-file-structure/2,3`).

What the fonts of a collection share is theirs to say, and nothing here depends on it: the tables that say which font it is and what its
characters are would be its own, and those with glyphs and instructions shared (`otff#the-font-collection-file-structure/7,14,15`). A
signature is at the end of the file (`otff#ttc-header/3`), and nothing here looks at it.
[`otff#table-directory/2-4`, `otff#the-font-collection-file-structure/1`, `otff#ttc-header/6`, `otff/TTCHeader Version 1.0/1`] -/
def directories (file : Bytes) : Read (Array Nat) := do
  if (← Tag.shape.read file 0) = Tag.of "ttcf" then
    (← TTCHeader.read file).tableDirectoryOffsets.toArray
  else return #[0]

/-- What a font can say its version is: 1.0, 'OTTO', and 'true' in fonts for Apple's systems. A font with TrueType outlines has the first,
and one with `CFF ` or `CFF2` the second (`otff#table-directory/6,7`). Apple's is none of OpenType's (`otff#table-directory/9`), and
browsers read it.
[`otff#table-directory/8`, `otff/TableDirectory/1`] -/
def versions : List Nat := [0x00010000, (Tag.of "OTTO").code, (Tag.of "true").code]

/-- The font with an index in a file.
[`otff#the-font-collection-file-structure/4`] -/
def ofFile (data : ByteArray) (index : Nat := 0) : Read Font := do
  let file := Bytes.ofFile data
  let some offset := (← directories file)[index]? | throw "no font with this index"
  let directory ← TableDirectory.read file offset
  unless versions.contains directory.sfntVersion do throw "an unknown version of a font"
  return { file, sfntVersion := directory.sfntVersion, tables := ← directory.tableRecords.toArray }

/-- The bytes of the table with a tag, if the font has one. Of two with the same tag it is the first: the standard
allows one only, and says that applications take any or refuse the font.
[`otff#table-directory/31,43,44`, `otff#the-font-collection-file-structure/5,6`] -/
def table? (f : Font) (tag : Tag) : Read (Option Bytes) :=
  match f.tables.find? (·.tableTag = tag) with
  | none => .ok none
  | some r => match f.file.sub r.offset r.length with
    | .ok b => .ok (some b)
    | .error _ => throw s!"the table {tag} reaches beyond the end of the file"

/-- The bytes of a table that a font can do without, and the header that it begins with, which has its version. A table whose major version
is not known counts as missing (`otff#table-version-numbers/29`).
[`otff#table-version-numbers/23`] -/
def known? {α : Type} (f : Font) (tag : Tag) (header : Bytes → Read α) : Read (Option (Bytes × α)) := do
  let some b ← f.table? tag | return none
  return (← ifKnown (header b)).map (b, ·)

/-- The bytes of a table the font has to have. -/
def table (f : Font) (tag : Tag) : Read Bytes := do
  let some b ← f.table? tag | throw s!"no table {tag}"
  return b

end Font

/-- The checksum of a table: the sum of its `uint32` units modulo 2^32 (`otff#calculating-checksums`). Data whose length is no multiple of
four is filled up with zeros (`otff#calculating-checksums/6`).
[`otff#calculating-checksums/1,3,4`] -/
def checksum (b : Bytes) : Nat :=
  let byte (i : Nat) : Nat := if h : i < b.size then (b.get i h).toNat else 0
  (List.range ((b.size + 3) / 4)).foldl (init := 0) fun sum k =>
    (sum + ((byte (4 * k) * 0x100 + byte (4 * k + 1)) * 0x100 + byte (4 * k + 2)) * 0x100 + byte (4 * k + 3))
      % 0x100000000

end Fonts
