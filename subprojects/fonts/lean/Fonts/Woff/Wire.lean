import Fonts.Sfnt
import Fonts.Directory

/-!
# Fonts in other clothes

What WOFF 1.0 and WOFF 2.0 share: numbers that are written, blocks of a file that follow each other, and a font file that is put together from
tables (WOFF 1.0 §3 to §5; WOFF 2.0 §3).
-/

namespace Fonts.Woff

/-! ## Writing (WOFF 1.0 §3, WOFF 2.0 §3.1) -/

def put8 (out : ByteArray) (n : Nat) : ByteArray := out.push (UInt8.ofNat n)
def put16 (out : ByteArray) (n : Nat) : ByteArray := put8 (put8 out (n / 0x100)) n
def put32 (out : ByteArray) (n : Nat) : ByteArray := put16 (put16 out (n / 0x10000)) (n % 0x10000)
def putInt16 (out : ByteArray) (x : Int) : ByteArray := put16 out (x % 0x10000).toNat

/-- The next multiple of four. -/
def round4 (n : Nat) : Nat := (n + 3) / 4 * 4

/-- With null bytes up to the next multiple of four. -/
def pad4 (out : ByteArray) : ByteArray := (round4 out.size - out.size).repeat (·.push 0) out

/-! ## Blocks -/

/-- A part of a file that its header or its directory names. -/
structure Block where
  offset : Nat
  length : Nat
deriving Repr, DecidableEq, Inhabited

/-- Whether the bytes from one place to another are only what fills up a block: at most three null bytes, up to a multiple of four. The decoder that all browsers
have for WOFF 2.0 looks at none of them (`docs/disagreements.md`); `takesAny` is for that. -/
def isPadding (b : Bytes) (from_ to : Nat) (takesAny : Bool := false) : Read Bool := do
  if to < from_ ∨ to > round4 from_ then return false
  if takesAny then return true
  (List.range' from_ (to - from_)).allM fun k => return (← b.u8 k) = 0

/-- Whether a block comes before another one, or could: of two at one place the shorter one is first, since an empty table is where the next one begins. -/
def Block.isBefore (a b : Block) : Bool := a.offset < b.offset || (a.offset = b.offset && a.length ≤ b.length)

/-- The blocks of a file in their order: each begins at the next multiple of four behind the one before, with nothing but null bytes between, and nothing is
behind the last one but what fills it up. So no two overlap, none goes beyond the end of the file, and there is no data that nobody names (WOFF 1.0 §3 and §5;
WOFF 2.0 §3). Private data end where the file ends, without anything behind them: then `endsWithFile` is set (WOFF 1.0 §8, WOFF 2.0 §7). -/
def mustFollow (b : Bytes) (start : Nat) (blocks : List Block) (endsWithFile : Bool := false) (takesAny : Bool := false) : Read Unit := do
  let mut last := start
  for one in blocks do
    if one.offset ≠ round4 last then throw "blocks of a font file with a gap between them, or over each other"
    unless ← isPadding b last one.offset takesAny do throw "bytes between the blocks of a font file"
    if one.offset + one.length > b.size then throw "a block beyond the end of the file"
    last := one.offset + one.length
  if endsWithFile && last ≠ b.size then throw "bytes behind the private data of a font file"
  unless ← isPadding b last b.size takesAny do throw "bytes behind the last block of a font file"

/-- The metadata and the private data, as both headers have them. -/
structure Extras where
  metadata? : Option (Block × Nat) := none
  private? : Option Block := none
deriving Repr, Inhabited

/-- What the last five fields of a header say: a block that is not there has 0 in all of its fields (WOFF 1.0 §4). -/
def Extras.of (metaOffset metaLength metaOrigLength privOffset privLength : Nat) : Read Extras := do
  let metadata? ← if metaOffset = 0 ∧ metaLength = 0 ∧ metaOrigLength = 0 then pure none
    else if metaOffset = 0 ∨ metaLength = 0 then throw "metadata without a place or a length"
    else pure (some (⟨metaOffset, metaLength⟩, metaOrigLength))
  let private? ← if privOffset = 0 ∧ privLength = 0 then pure none
    else if privOffset = 0 ∨ privLength = 0 then throw "private data without a place or a length"
    else pure (some ⟨privOffset, privLength⟩)
  return { metadata?, private? }

def Extras.blocks (e : Extras) : List Block := (e.metadata?.map (·.1)).toList ++ e.private?.toList

/-! ## Font files -/

/-- A table that a font file is made of. -/
structure Table where
  tag : Tag
  data : ByteArray
  checksum : Nat
deriving Inhabited

/-- The bytes of the first part of a font: its version, the number of its tables with the three numbers that follow from it (`searchFields`), and a record for
each table in the order of the tags, with its place in the file. -/
def directoryOf (flavor : Nat) (records : List (Table × Nat)) (out : ByteArray := .empty) : ByteArray :=
  let n := records.length
  let (searchRange, entrySelector, rangeShift) := searchFields n
  let out := put16 (put16 (put16 (put16 (put32 out flavor) n) searchRange) entrySelector) rangeShift
  (records.mergeSort fun a b => a.1.tag.code ≤ b.1.tag.code).foldl (init := out) fun out (t, offset) =>
    put32 (put32 (put32 (put32 out t.tag.code) t.checksum) offset) t.data.size

/-- A font of some tables, which stand behind its directory in this order, each filled up to a multiple of four. -/
def fontOf (flavor : Nat) (tables : List Table) : ByteArray :=
  let start := 12 + 16 * tables.length
  let (records, _) := tables.foldl (init := (([] : List (Table × Nat)), start)) fun (all, at_) t => ((t, at_) :: all, at_ + round4 t.data.size)
  tables.foldl (init := directoryOf flavor records) fun out t => pad4 (out ++ t.data)

/-- The checksum that a table has. That of `head` counts without the adjustment in it. -/
def checksumOf (tag : Tag) (data : ByteArray) : Nat :=
  tableChecksum tag (.ofFile data)

/-- Whether a font is well-formed enough to come back bit by bit (WOFF 1.0 §5): the checksums of its tables and the one of the whole font, which `head` has, and the
numbers for a binary search are right, its directory is in the order of the tags and has each once, all of its tables are filled up with null bytes, none is over
another one, and nothing is between them. -/
def isWellFormed (f : Font) (header : TableDirectory) : Read Bool := do
  let records := f.tables.toList
  let areRight ← records.allM fun r => return r.checksum = checksumOf r.tableTag (← f.file.sub r.offset r.length).toByteArray
  let isRight := !records.any (·.tableTag = .of "head") || checksum f.file = 0xB1B0AFBA
  let areInOrder := (records.zip (records.drop 1)).all fun (a, b) => a.tableTag.code < b.tableTag.code
  let blocks := (records.map fun r => (⟨r.offset, r.length⟩ : Block)).mergeSort Block.isBefore
  let areApart := match mustFollow f.file (12 + 16 * records.length) blocks with
    | .ok _ => true
    | .error _ => false
  return areRight && isRight && areInOrder && areApart && f.file.size % 4 = 0 && (header.searchRange, header.entrySelector, header.rangeShift) = searchFields records.length

end Fonts.Woff
