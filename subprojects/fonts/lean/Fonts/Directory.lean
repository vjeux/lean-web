import Fonts.Places
import Fonts.Sfnt

/-!
# What the standard asks of a directory of tables

The standard (`otff#table-directory`, `otff#calculating-checksums`) has rules for who writes a font. None of them decides here whether one
is read; a browser's sanitizer can refuse a font for some of them (spec 064 FR11). This is what they say, as something that can be asked.
-/

namespace Fonts

/-- The checksum that a directory has for a table. That of `head` is made while `checksumAdjustment`, its third `uint32`, is 0, whatever
the font has there (`otff#calculating-checksums/14`).
[`otff#calculating-checksums/7,9,10`] -/
def tableChecksum (tag : Tag) (b : Bytes) : Nat :=
  let adjustment := if tag = .of "head" then (b.u32 8).toOption.getD 0 else 0
  (checksum b + 0x100000000 - adjustment) % 0x100000000

/-- What `checksumAdjustment` is for a font that has 0 there: 0xB1B0AFBA less the checksum of the whole font
(`otff#calculating-checksums`). With it the font adds up to that constant.
[`head/table/4`, `otff#calculating-checksums/11-13`] -/
def checksumAdjustment (font : Bytes) : Nat := (0xB1B0AFBA + 0x100000000 - checksum font) % 0x100000000

/-- "Optimized Table Ordering" (OpenType 1.9.1, `recom`): the tables of a font in the order in which Windows loads them fastest, one for fonts with TrueType outlines and one for those with `CFF `. The
others stand behind them, "as convenient": here by their tags, but for `DSIG`, which is the last one. -/
def optimizedOrder (hasCff : Bool) : List String :=
  if hasCff then ["head", "hhea", "maxp", "OS/2", "name", "cmap", "post", "CFF "]
  else ["head", "hhea", "maxp", "OS/2", "hmtx", "LTSH", "VDMX", "hdmx", "cmap", "fpgm", "prep", "cvt ", "loca", "glyf", "kern", "name", "post", "gasp", "PCLT"]

/-- Where a table stands in that order: its place, and among those that the order doesn't name its tag. -/
def optimizedPlace (hasCff : Bool) (tag : Tag) : Nat :=
  let order := optimizedOrder hasCff
  let others := order.length
  match order.idxOf? tag.toString with
  | some k => k
  | none => if tag = .of "DSIG" then others + 0x100000000 else others + tag.code

/-- The tags of a list. -/
def tagsOf (tables : List Values) : List Tag := tables.flatMap fun list => list.rows.map fun (code, _, _) => ⟨code.toNat⟩

/-- The tables that the standard has, from its lists of them (`otff#font-tables`). A font can have others, which are none of its business.
[`otff#table-directory/34`] -/
def standardTables : List Tag :=
  [RequiredTables.tables, TrueTypeTables.tables, CffTables.tables, SvgTables.tables, BitmapTables.tables, LayoutTables.tables,
    VariationTables.tables, ColorTables.tables, OtherTables.tables].flatMap tagsOf

/-- What the standard asks of every font (`otff#required-tables/1`), with `STAT` of one that has variations
(`otff#other-opentype-tables/1`), and this one does not have. Such a font is read all the same, and what needs one of these tables says so.
[`otff/Tables used for OpenType Font Variations/1`] -/
def Font.missingTables (f : Font) : List Tag :=
  let has (tag : Tag) : Bool := f.tables.any (·.tableTag = tag)
  (tagsOf RequiredTables.tables ++ if has VariationTables.fvar then [VariationTables.STAT] else []).filter (!has ·)

/-- A rule for a directory. -/
inductive DirectoryRule where
  /-- The fields that help a binary search are right, for old programs that use them (`otff#table-directory/21`). -/
  | searchFields
  /-- The records are in the order of their tags (`otff#table-directory/27`). -/
  | sorted
  /-- No table of the standard is there twice (`otff#table-directory/30`). Of others the specification that has them says how many a font can
  have (`otff#table-directory`). -/
  | once
  /-- Each tag is one (`otff#data-types/28,33,34`). A font can have tables that the standard does not know, whose tags Microsoft would like
  to hear of (`otff#table-directory/36`). -/
  | tags
  /-- Every table begins at a multiple of four (`otff#table-directory/38`). -/
  | aligned
  /-- What is between tables is 0 (`otff#table-directory/38`). In a collection the tables of all of its fonts count, and what is between them
  can be a directory. -/
  | padded
  /-- No table has bytes in common with another one (`otff#table-directory/42`), in a collection with one of another font either. One that is
  there under two tags, or that two fonts share, is no other one. -/
  | apart
  /-- The length of a table is that of its data, without what fills it up (`otff#table-directory/39`, `otff#calculating-checksums/5`), so
  that it ends in the file; and the record has the table's checksum, in a collection too (`otff#calculating-checksums/15`). -/
  | checksums
  /-- `checksumAdjustment` of `head` is what `adjustment` says. In a collection it says nothing, and can be 0
  (`otff#calculating-checksums`). -/
  | wholeChecksum
  /-- The signature of a collection is behind all tables of its fonts, at the end of the file (`otff#ttc-header/3`,
  `dsig#signatures-for-font-collection-files/1`), and begins at a multiple of four like every table. Without one the numbers for it are 0
  (`otff#ttc-header`). -/
  | signature
deriving DecidableEq, Repr

/-- The name of a rule, for whoever reads it. -/
def DirectoryRule.name : DirectoryRule → String
  | .searchFields => "searchFields" | .sorted => "sorted" | .once => "once" | .tags => "tags" | .aligned => "aligned" | .padded => "padded"
  | .apart => "apart" | .checksums => "checksums" | .wholeChecksum => "wholeChecksum" | .signature => "signature"

/-- Where the tables of a font are, in the order of its records. -/
def Font.places (f : Font) : List Range := f.tables.toList.map fun r => (r.offset, r.length)

/-- The parts of a collection: where they are in the file. -/
structure Collection where
  header : TTCHeader
  /-- The tables of all of its fonts. -/
  tables : List Range
  /-- The directories of its fonts, any of which can be between tables. -/
  directories : List Range

/-- The signature of a collection, a table that is in no directory (`otff#ttc-header`).
[`otff/TTCHeader Version 2.0/4-6`] -/
def Collection.signature (c : Collection) : Option Range := do
  guard (c.header.dsigTag = some (Tag.of "DSIG").code)
  return (← c.header.dsigOffset, ← c.header.dsigLength)

/-- The rules that the directory of a font breaks, which is alone in its file or in a collection.
[`otff#calculating-checksums/16`, `otff#table-directory/35,40`, `otff#ttc-header/2`] -/
def Font.brokenRules (f : Font) (directory : TableDirectory) (collection : Option Collection := none) : List DirectoryRule :=
  let tables := f.tables.toList
  -- the places of all tables of the file
  let places := match collection with
    | none => f.places
    | some c => c.tables ++ c.signature.toList
  let isZero (i : Nat) : Bool := (f.file.u8 i).toOption = some 0
  let isOfADirectory (i : Nat) : Bool := collection.any (·.directories.any (·.Has i))
  let isRight (r : TableRecord) : Bool :=
    (f.file.sub r.offset r.length).toOption.any fun b => tableChecksum r.tableTag b = r.checksum
  let ofStandard := (tables.map (·.tableTag)).filter standardTables.contains
  let holds : DirectoryRule → Bool
    | .searchFields =>
      (directory.searchRange, directory.entrySelector, directory.rangeShift) = Fonts.searchFields directory.numTables
    | .sorted => (tables.zip (tables.drop 1)).all fun (a, b) => a.tableTag.code ≤ b.tableTag.code
    | .once => ofStandard.Nodup
    | .tags => tables.all (·.tableTag.isValid)
    | .aligned => tables.all (·.offset % 4 = 0)
    | .padded => (Places.between places).all fun (end_, next) =>
      -- an offset can be any number, and where the file ends there is no 0
      next ≤ end_ || (next ≤ f.file.size && (List.range (next - end_)).all fun k => isZero (end_ + k) || isOfADirectory (end_ + k))
    | .apart => f.places.all fun r => places.all fun s => r = s ∨ r.isApart s
    | .checksums => tables.all isRight
    | .wholeChecksum => collection.isSome || (checksum f.file = 0xB1B0AFBA)
    | .signature => collection.all fun c => match c.signature with
      | none => [c.header.dsigTag, c.header.dsigLength, c.header.dsigOffset].all (·.getD 0 = 0)
      | some (start, size) =>
        -- at most three bytes behind it fill it up
        start % 4 = 0 && c.tables.all (fun r => r.1 + r.2 ≤ start) && start + size ≤ f.file.size && f.file.size ≤ (start + size + 3) / 4 * 4
  [.searchFields, .sorted, .once, .tags, .aligned, .padded, .apart, .checksums, .wholeChecksum, .signature].filter (!holds ·)

/-- The parts of a file that is a collection, whose fonts have these directories, each with where it begins and ends. -/
def collection? (file : Bytes) (fonts : List Font) (directories : List (Nat × Nat)) : Read (Option Collection) := do
  if (← Tag.shape.read file 0) ≠ Tag.of "ttcf" then return none
  return some {
    header := ← TTCHeader.read file
    tables := fonts.flatMap (·.places)
    directories := directories.map fun (start, end_) => (start, end_ - start) }

/-- The rules that each font of a file breaks. -/
def brokenRulesOfFile (data : ByteArray) : Read (List (List DirectoryRule)) := do
  let file := Bytes.ofFile data
  let starts ← Font.directories file
  let fonts ← (List.range starts.size).mapM fun index => Font.ofFile data index
  let directories ← starts.toList.mapM fun start => TableDirectory.readThen file start
  let collection ← collection? file fonts (starts.toList.zip (directories.map (·.2)))
  return (fonts.zip directories).map fun (font, directory, _) => font.brokenRules directory collection

end Fonts
