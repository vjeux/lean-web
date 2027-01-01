import Fonts.Woff.Wire
import Fonts.Gen.Woff
import Fonts.TrueType.Exact
import Compression.Brotli.Stream

/-!
# WOFF 2.0

A font whose tables are one stream of Brotli, some of them rewritten before (WOFF File Format 2.0, W3C Recommendation of 2024-08-08). `unpack` gives the font of
a file, or the collection of fonts; `pack` makes a file of a font.
-/

namespace Fonts.Woff.Two

/-! ## Numbers with several lengths (§3.1) -/

/-- A number up to 65535 in one to three bytes (§3.1, "255UInt16 Data Type"): 253 stands for two bytes behind it, and 255 and 254 for one, to which 253 or 506 is added. A number can be
written in several ways, and all are read. -/
def read255 (b : Bytes) (offset : Nat) : Read (Nat × Nat) := do
  let code ← b.u8 offset
  if code = 253 then return (← b.u16 (offset + 1), offset + 3)
  else if code = 255 then return ((← b.u8 (offset + 1)) + 253, offset + 2)
  else if code = 254 then return ((← b.u8 (offset + 1)) + 506, offset + 2)
  else return (code, offset + 1)

/-- The shortest way to write one, always the same for a number: up to 252 as it is, and up to 761 in two bytes. -/
def put255 (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 253 then put8 out n
  else if n < 506 then put8 (put8 out 255) (n - 253)
  else if n < 762 then put8 (put8 out 254) (n - 506)
  else put16 (put8 out 253) n

/-- A number up to 2^32 - 1 with seven bits in each byte, the last one without its highest bit (§3.1, "UIntBase128 Data Type"). Zeros at its start, more than five bytes and a larger
number make the file wrong. -/
def readBase128 (b : Bytes) (offset : Nat) : Read (Nat × Nat) := go 5 0 offset
where go : Nat → Nat → Nat → Read (Nat × Nat)
  | 0, _, _ => throw "a length in more than five bytes"
  | left + 1, sum, at_ => do
    let byte ← b.u8 at_
    if left = 4 ∧ byte = 0x80 then throw "a length that begins with a zero"
    if sum ≥ 2 ^ 25 then throw "a length above 2^32"
    let sum := sum * 0x80 + byte % 0x80
    if byte < 0x80 then return (sum, at_ + 1) else go left sum (at_ + 1)

/-- The shortest way to write one, which is the only one that is right. -/
def putBase128 (out : ByteArray) (n : Nat) : ByteArray :=
  let digits := go 5 n []
  digits.foldl put8 out
where go : Nat → Nat → List Nat → List Nat
  | 0, _, all => all
  | left + 1, n, all =>
    let all := (n % 0x80 + if all.isEmpty then 0 else 0x80) :: all
    if n < 0x80 then all else go left (n / 0x80) all

/-! ## Header and directories (§3.2, §4) -/

/-- `wOF2`. -/
def signature : Nat := 0x774F4632

/-- "WOFF2 Header". -/
structure Header where
  flavor : Nat
  length : Nat
  numTables : Nat
  /-- What it says about the size of the font is only for whoever makes room for it: another one is no reason to refuse the font. -/
  totalSfntSize : Nat
  totalCompressedSize : Nat
  majorVersion : Nat := 0
  minorVersion : Nat := 0
  extras : Extras := {}
deriving Inhabited

def headerSize : Nat := 48

/-- The header of a file. Another signature makes it no WOFF2 file; a reserved field that is not 0 is no reason to refuse one. -/
def Header.read (b : Bytes) : Read Header := do
  if (← b.u32 0) ≠ signature then throw "no WOFF2 file"
  if (← b.u32 8) ≠ b.size then throw "a WOFF2 file whose length is another one"
  return { flavor := ← b.u32 4, length := ← b.u32 8, numTables := ← b.u16 12, totalSfntSize := ← b.u32 16, totalCompressedSize := ← b.u32 20
           majorVersion := ← b.u16 24, minorVersion := ← b.u16 26
           extras := ← Extras.of (← b.u32 28) (← b.u32 32) (← b.u32 36) (← b.u32 40) (← b.u32 44) }

/-- "TableDirectoryEntry", with the transform by its number: for `glyf` and `loca` 3 is none and 0 the one of §5.1 and §5.3, for `hmtx` 0 is none and 1 the one of §5.4,
and for all others 0 is none. No other number is known. -/
structure Entry where
  tag : Tag
  transform : Nat
  origLength : Nat
  /-- How many bytes it has in the stream, if it was rewritten. -/
  transformLength? : Option Nat := none
deriving Repr, DecidableEq, Inhabited

def isGlyphs (tag : Tag) : Bool := tag = .of "glyf" || tag = .of "loca"

/-- Whether a transform changes nothing, for a tag. -/
def isNull (tag : Tag) (transform : Nat) : Bool := if isGlyphs tag then transform = 3 else transform = 0

def Entry.size (e : Entry) : Nat := e.transformLength?.getD e.origLength

/-- An entry at an offset, and the offset after it. A tag that has a number can also be written out. -/
def Entry.read (b : Bytes) (offset : Nat) : Read (Entry × Nat) := do
  let flags ← b.u8 offset
  let (tag, offset) ← if flags % 0x40 = 63 then pure ((⟨← b.u32 (offset + 1)⟩ : Tag), offset + 5) else pure (.of knownTags[flags % 0x40]!, offset + 1)
  let transform := flags / 0x40
  let (origLength, offset) ← readBase128 b offset
  if isNull tag transform then return ({ tag, transform, origLength }, offset)
  if !(isGlyphs tag && transform = 0) && !(tag = .of "hmtx" && transform = 1) then throw "a table with a transform that nobody knows"
  let (transformLength, offset) ← readBase128 b offset
  return ({ tag, transform, origLength, transformLength? := some transformLength }, offset)

/-- "CollectionFontEntry": a font of a collection, by the places of its tables in the directory. -/
structure FontEntry where
  flavor : Nat
  tables : List Nat
deriving Repr, DecidableEq, Inhabited

private def many {α : Type} (read : Nat → Read (α × Nat)) : (n offset : Nat) → Read (List α × Nat)
  | 0, offset => return ([], offset)
  | n + 1, offset => do
    let (a, offset) ← read offset
    let (rest, offset) ← many read n offset
    return (a :: rest, offset)

def FontEntry.read (b : Bytes) (offset : Nat) : Read (FontEntry × Nat) := do
  let (numTables, offset) ← read255 b offset
  let flavor ← b.u32 offset
  let (tables, offset) ← many (read255 b) numTables (offset + 4)
  return ({ flavor, tables }, offset)

/-- `ttcf`: the file is a collection. -/
def isCollection (h : Header) : Bool := h.flavor = 0x74746366

/-- The directories of a file: the entries, the version and the fonts of a collection, and where the stream begins. -/
structure Directory where
  entries : List Entry
  collection? : Option (Nat × List FontEntry) := none
  behind : Nat
deriving Inhabited

def Directory.read (b : Bytes) (h : Header) : Read Directory := do
  let (entries, offset) ← many (Entry.read b) h.numTables headerSize
  if !isCollection h then return { entries, behind := offset }
  let version ← b.u32 offset
  let (numFonts, offset) ← read255 b (offset + 4)
  let (fonts, offset) ← many (FontEntry.read b) numFonts offset
  return { entries, collection? := some (version, fonts), behind := offset }

/-! ## Points of simple glyphs (§5.2) -/

/-- One row of the table "Triplet Encoding": how many bytes a point has behind its flag, how many bits of them are x and y, and what is added to both and which
sign they get. -/
structure Triplet where
  bytes : Nat
  xBits : Nat
  yBits : Nat
  deltaX : Nat
  deltaY : Nat
  isXNegative : Bool
  isYNegative : Bool
deriving Repr, DecidableEq, Inhabited

def Triplet.of (row : Nat × Nat × Nat × Nat × Nat × Bool × Bool) : Triplet :=
  let (byteCount, xBits, yBits, deltaX, deltaY, xSign, ySign) := row
  ⟨byteCount - 1, xBits, yBits, deltaX, deltaY, xSign, ySign⟩

/-- How far a point is from the one before it: x and y are the bits behind each other, x first. -/
def Triplet.read (t : Triplet) (b : Bytes) (offset : Nat) : Read ((Int × Int) × Nat) := do
  let mut n := 0
  for k in [0:t.bytes] do n := n * 0x100 + (← b.u8 (offset + k))
  let y := n % 2 ^ t.yBits
  let x := n / 2 ^ t.yBits
  let signed (v delta : Nat) (isNegative : Bool) : Int := if isNegative then -((v + delta : Nat) : Int) else (v + delta : Nat)
  return ((signed x t.deltaX t.isXNegative, signed y t.deltaY t.isYNegative), offset + t.bytes)

/-- The first row that can say how far a point is, by the size of what is behind the flag: the table has them from the shortest to the longest. -/
def tripletFor? (dx dy : Int) : Option (Nat × Triplet) :=
  (triplets.zipIdx.map fun (row, k) => (k, Triplet.of row)).find? fun (_, t) =>
    let fits (v : Int) (bits delta : Nat) (isNegative : Bool) : Bool :=
      let own := if isNegative then -v else v
      (delta : Int) ≤ own && own < delta + 2 ^ bits
    fits dx t.xBits t.deltaX t.isXNegative && fits dy t.yBits t.deltaY t.isYNegative

/-! ## `glyf` and `loca` (§5.1, §5.3) -/

/-- "Transformed glyf Table": the numbers in front of the streams. -/
structure GlyfHeader where
  hasOverlaps : Bool
  numGlyphs : Nat
  /-- Whether `loca` has long offsets. -/
  isLong : Bool
  /-- The sizes of the seven streams. -/
  sizes : List Nat
deriving Repr, Inhabited

/-- The bytes of `bboxBitmap`: a bit for each glyph, up to a multiple of four bytes (§5.1). -/
def bitmapSize (numGlyphs : Nat) : Nat := 4 * ((numGlyphs + 31) / 32)

/-- The bit of a glyph: the first one is the highest of the first byte. -/
def bitOf (b : Bytes) (glyph : Nat) : Read Bool := return (← b.u8 (glyph / 8)).testBit (7 - glyph % 8)

/-- The streams of a transformed `glyf`. -/
structure Streams where
  contours : Bytes
  points : Bytes
  flags : Bytes
  glyphs : Bytes
  composites : Bytes
  boxBits : Bytes
  boxes : Bytes
  instructions : Bytes
  overlaps? : Option Bytes
deriving Inhabited

/-- How many bytes `overlapSimpleBitmap` has: a bit for each glyph, and nothing asks for more than whole bytes (§5.1). -/
def overlapSize (numGlyphs : Nat) : Nat := (numGlyphs + 7) / 8

def readGlyf (b : Bytes) : Read (GlyfHeader × Streams) := do
  let optionFlags ← b.u16 2
  let numGlyphs ← b.u16 4
  let sizes ← (List.range 7).mapM fun k => b.u32 (8 + 4 * k)
  let hasOverlaps := optionFlags.testBit 0
  let start (k : Nat) : Nat := 36 + (sizes.take k).foldl (· + ·) 0
  let stream (k : Nat) : Read Bytes := b.sub (start k) sizes[k]!
  let bits := bitmapSize numGlyphs
  let box ← stream 5
  let overlaps := if hasOverlaps then overlapSize numGlyphs else 0
  if start 7 + overlaps ≠ b.size then throw "a transformed glyf table with streams of another size"
  return ({ hasOverlaps, numGlyphs, isLong := (← b.u16 6) ≠ 0, sizes },
    { contours := ← stream 0, points := ← stream 1, flags := ← stream 2, glyphs := ← stream 3, composites := ← stream 4, boxBits := ← box.sub 0 bits
      boxes := ← box.drop bits, instructions := ← stream 6, overlaps? := ← if hasOverlaps then some <$> b.sub (start 7) overlaps else pure none })

/-- How far each stream was read. -/
structure Places where
  points : Nat := 0
  flags : Nat := 0
  glyphs : Nat := 0
  composites : Nat := 0
  boxes : Nat := 0
  instructions : Nat := 0
deriving Repr, Inhabited, DecidableEq

/-- The flags of a glyph's points, one that comes again and again only once with how many more there are, at most 255 (REPEAT_FLAG). -/
def putFlags (out : ByteArray) : (flags : List Nat) → ByteArray
  | [] => out
  | flag :: rest => go out flag 0 rest
where
  put (out : ByteArray) (flag more : Nat) : ByteArray := if more = 0 then put8 out flag else put8 (put8 out (flag + TrueType.PointFlag.REPEAT_FLAG)) more
  go (out : ByteArray) (flag more : Nat) : List Nat → ByteArray
    | [] => put out flag more
    | next :: rest => if next = flag ∧ more < 255 then go out flag (more + 1) rest else go (put out flag more) next 0 rest

/-- The two arrays of coordinates and the flags of a glyph in its own format, each number as short as `glyf` has it and flags that repeat only once. -/
def putPoints (out : ByteArray) (points : List (Int × Int × Bool)) (hasOverlap : Bool) : ByteArray :=
  let kind (d : Int) (short same : Nat) : Nat := if d = 0 then same else if d.natAbs < 0x100 then short + (if d > 0 then same else 0) else 0
  let flag (p : Int × Int × Bool) (isFirst : Bool) : Nat :=
    (if p.2.2 then TrueType.PointFlag.ON_CURVE_POINT else 0) + kind p.1 TrueType.PointFlag.X_SHORT_VECTOR TrueType.PointFlag.X_IS_SAME_OR_POSITIVE_X_SHORT_VECTOR +
      kind p.2.1 TrueType.PointFlag.Y_SHORT_VECTOR TrueType.PointFlag.Y_IS_SAME_OR_POSITIVE_Y_SHORT_VECTOR + if isFirst && hasOverlap then TrueType.PointFlag.OVERLAP_SIMPLE else 0
  let put (out : ByteArray) (d : Int) : ByteArray := if d = 0 then out else if d.natAbs < 0x100 then put8 out d.natAbs else putInt16 out d
  let out := putFlags out (points.zipIdx.map fun (p, k) => flag p (k = 0))
  let out := points.foldl (init := out) fun out p => put out p.1
  points.foldl (init := out) fun out p => put out p.2.1

/-- The number of bytes behind the flags of a component: its glyph, its two arguments and its matrix (§5.1). -/
def componentSize (flags : Nat) : Nat :=
  let has (mask : Nat) := Fonts.has flags mask
  2 + (if has TrueType.ComponentFlag.ARG_1_AND_2_ARE_WORDS then 4 else 2) +
    if has TrueType.ComponentFlag.WE_HAVE_A_SCALE then 2 else if has TrueType.ComponentFlag.WE_HAVE_AN_X_AND_Y_SCALE then 4 else if has TrueType.ComponentFlag.WE_HAVE_A_TWO_BY_TWO then 8 else 0

/-- The components of a glyph from the stream, as they are, and whether one has instructions. The fuel is the length of the stream. -/
def copyComponents (b : Bytes) : (fuel offset : Nat) → (hasInstructions : Bool) → ByteArray → Read (ByteArray × Nat × Bool)
  | 0, _, _, _ => throw "components without an end"
  | fuel + 1, offset, hasInstructions, out => do
    let flags ← b.u16 offset
    let size := 2 + componentSize flags
    let out := out ++ (← b.sub offset size).toByteArray
    let hasInstructions := hasInstructions || Fonts.has flags TrueType.ComponentFlag.WE_HAVE_INSTRUCTIONS
    if Fonts.has flags TrueType.ComponentFlag.MORE_COMPONENTS then copyComponents b fuel (offset + size) hasInstructions out
    else return (out, offset + size, hasInstructions)

/-- One glyph of the streams, in the format of `glyf`, with its smallest x (§5.1): nothing for one without contours, which cannot have a box of its own; the points of
a simple one with the box that they need unless the font has another one; and the components of a composite one, whose box has to be there. -/
def glyphOf (s : Streams) (glyph : Nat) (p : Places) : Read (ByteArray × Int × Places) := do
  let count ← s.contours.i16 (2 * glyph)
  let hasBox ← bitOf s.boxBits glyph
  let readBox (p : Places) : Read (List Int × Places) := return (← (List.range 4).mapM fun k => s.boxes.i16 (p.boxes + 2 * k), { p with boxes := p.boxes + 8 })
  let instructions (out : ByteArray) (p : Places) : Read (ByteArray × Places) := do
    let (n, at_) ← read255 s.glyphs p.glyphs
    return (put16 out n ++ (← s.instructions.sub p.instructions n).toByteArray, { p with glyphs := at_, instructions := p.instructions + n })
  if count = 0 then
    if hasBox then throw "an empty glyph with a box"
    return (.empty, 0, p)
  else if count = -1 then
    if !hasBox then throw "a composite glyph without a box"
    let (box, p) ← readBox p
    let (out, at_, hasInstructions) ← copyComponents s.composites s.composites.size p.composites false (box.foldl putInt16 (putInt16 .empty count))
    let p := { p with composites := at_ }
    let (out, p) ← if hasInstructions then instructions out p else pure (out, p)
    return (out, box[0]!, p)
  else if count < 0 then throw "a glyph with a number of contours below -1"
  else
    let (sizes, at_) ← many (read255 s.points) count.toNat p.points
    let p := { p with points := at_ }
    let n := sizes.foldl (· + ·) 0
    let mut p := p
    let mut points : List (Int × Int × Bool) := []
    let mut x : Int := 0
    let mut y : Int := 0
    let mut box? : Option (Int × Int × Int × Int) := none
    for k in [0:n] do
      let flag ← s.flags.u8 (p.flags + k)
      let ((dx, dy), next) ← (Triplet.of triplets[flag % 0x80]!).read s.glyphs p.glyphs
      p := { p with glyphs := next }
      x := x + dx
      y := y + dy
      points := (dx, dy, flag < 0x80) :: points
      box? := some (match box? with
        | none => (x, y, x, y)
        | some (a, b, c, d) => (min a x, min b y, max c x, max d y))
    p := { p with flags := p.flags + n }
    let own := box?.getD (0, 0, 0, 0)
    let ends := (sizes.foldl (fun (all, sum) k => ((sum + k) :: all, sum + k)) (([] : List Nat), 0)).1.reverse
    let (box, p') ← if hasBox then readBox p else pure ([own.1, own.2.1, own.2.2.1, own.2.2.2], p)
    let hasOverlap ← match s.overlaps? with
      | some b => bitOf b glyph
      | none => pure false
    let head := box.foldl putInt16 (putInt16 .empty count)
    if ends.contains 0 then throw "a contour without points at the beginning of a glyph"
    let (out, last) ← instructions (ends.foldl (fun out e => put16 out (e - 1)) head) p'
    return (putPoints out points.reverse hasOverlap, box[0]!, last)

/-- `glyf` and `loca` from the streams (§5.1, §5.3), with the smallest x of each glyph. The glyphs begin at even places, as short offsets need it. How short a glyph is written is open, so one font can get
too long for them that was not (`docs/open-points.md`). -/
def glyfOf (b : Bytes) (origLocaLength : Nat) : Read (ByteArray × ByteArray × Array Int) := do
  let (h, s) ← readGlyf b
  if origLocaLength ≠ (h.numGlyphs + 1) * (if h.isLong then 4 else 2) then throw "a loca table of another size than its glyphs need"
  let mut p : Places := {}
  let mut glyf := ByteArray.empty
  let mut offsets : List Nat := [0]
  let mut lefts : Array Int := #[]
  for glyph in [0:h.numGlyphs] do
    let (own, left, next) ← glyphOf s glyph p
    p := next
    glyf := glyf ++ own
    if glyf.size % 2 = 1 then glyf := glyf.push 0
    offsets := glyf.size :: offsets
    lefts := lefts.push left
  if !h.isLong ∧ glyf.size ≥ 0x20000 then throw "glyphs that are too long for short offsets"
  return (glyf, offsets.reverse.foldl (fun out o => if h.isLong then put32 out o else put16 out (o / 2)) .empty, lefts)

/-! ## `hmtx` (§5.4) -/

/-- `hmtx` with the bearings that were left out: each is the smallest x of its glyph. At least one of the two arrays was, and no other bit of the flags is set. -/
def hmtxOf (b : Bytes) (numberOfHMetrics numGlyphs : Nat) (lefts : Array Int) : Read ByteArray := do
  let flags ← b.u8 0
  if flags = 0 ∨ flags > 3 then throw "a transformed hmtx table with other flags"
  let advances ← (List.range numberOfHMetrics).mapM fun k => b.u16 (1 + 2 * k)
  let first := 1 + 2 * numberOfHMetrics
  let own (k : Nat) : Read Int := do
    let some x := lefts[k]? | throw "a glyph without a box"
    return x
  let proportional ← (List.range numberOfHMetrics).mapM fun k => if flags.testBit 0 then own k else b.i16 (first + 2 * k)
  let second := first + if flags.testBit 0 then 0 else 2 * numberOfHMetrics
  let others := numGlyphs - numberOfHMetrics
  let monospaced ← (List.range others).mapM fun k => if flags.testBit 1 then own (numberOfHMetrics + k) else b.i16 (second + 2 * k)
  if second + (if flags.testBit 1 then 0 else 2 * others) ≠ b.size then throw "a transformed hmtx table of another size"
  let out := (advances.zip proportional).foldl (init := ByteArray.empty) fun out (a, l) => putInt16 (put16 out a) l
  return monospaced.foldl putInt16 out

/-! ## Fonts -/

/-- `head` with the adjustment for a whole font: it is 0 while everything is added up (§5). -/
def withAdjustment (head : ByteArray) (adjustment : Nat) : ByteArray :=
  if head.size < 12 then head else head.extract 0 8 ++ put32 .empty adjustment ++ head.extract 12 head.size

/-- The parts of the stream by the directory: as long as the entries say together, and no byte more. -/
def partsOf (stream : ByteArray) (entries : List Entry) : Read (List Bytes) := do
  let b := Bytes.ofFile stream
  if (entries.map (·.size)).foldl (· + ·) 0 ≠ b.size then throw "a stream of another length than its tables"
  let (parts, _) ← entries.foldlM (init := (([] : List Bytes), 0)) fun (all, at_) e => return ((← b.sub at_ e.size) :: all, at_ + e.size)
  return parts.reverse

/-- The tables of a font from their entries and their parts of the stream, in the order of the directory. `glyf` and `loca` are both rewritten or neither is, and `loca`
has no bytes in the stream then; `hmtx` is made after them, with `hhea` and `maxp` of the same font. -/
def tablesOf (own : List (Entry × Bytes)) : Read (List Table) := do
  let find (tag : String) : Option (Entry × Bytes) := own.find? fun (e, _) => e.tag = .of tag
  let made? ← match find "glyf", find "loca" with
    | some (g, b), some (l, _) =>
      if g.transform ≠ l.transform then throw "one of glyf and loca is rewritten, and not the other one"
      if g.transform = 3 then pure none
      else if l.transformLength? ≠ some 0 then throw "a rewritten loca table with bytes"
      else some <$> glyfOf b l.origLength
    | none, none => pure none
    | _, _ => throw "one of glyf and loca without the other one"
  -- the smallest x of each glyph: from the streams, or for glyphs that are there as they were, each of which begins with its number of contours and its box
  let lefts : Read (Array Int) := match made? with
    | some (_, _, lefts) => return lefts
    | none => do
      let (some (_, maxp), some (_, glyf), some (_, loca), some (_, head)) := (find "maxp", find "glyf", find "loca", find "head")
        | throw "a rewritten hmtx table without glyphs"
      let isLong := (← head.i16 50) ≠ 0
      let place (k : Nat) : Read Nat := do if isLong then loca.u32 (4 * k) else return 2 * (← loca.u16 (2 * k))
      (Array.range (← maxp.u16 4)).mapM fun k => do
        let start ← place k
        if start = (← place (k + 1)) then return 0 else glyf.i16 (start + 2)
  own.mapM fun (e, b) => do
    let data ← if isNull e.tag e.transform then pure b.toByteArray
      else if e.tag = .of "glyf" then pure ((made?.map (·.1)).getD .empty)
      else if e.tag = .of "loca" then pure ((made?.map (·.2.1)).getD .empty)
      else do
        let (some (_, hhea), some (_, maxp)) := (find "hhea", find "maxp") | throw "a rewritten hmtx table without hhea and maxp"
        hmtxOf b (← hhea.u16 34) (← maxp.u16 4) (← lefts)
    return { tag := e.tag, data, checksum := checksumOf e.tag data }

/-- Whether the file is in the order that the text asks for (§5.5): in a font `loca` comes after `glyf`, and in a collection right after it. -/
def isInOrder (entries : List Entry) (isCollection : Bool) : Bool :=
  let places := entries.zipIdx
  let locas := places.filter fun (e, _) => e.tag = .of "loca"
  locas.all fun (_, k) =>
    if isCollection then k ≥ 1 && (entries[k - 1]?.any fun e => e.tag = .of "glyf")
    else (places.any fun (e, j) => e.tag = .of "glyf" && j < k) || !(entries.any fun e => e.tag = .of "glyf")

/-- A font with its checksums and the adjustment of `head`, which are computed again for every font (§5). -/
def fontWith (flavor : Nat) (tables : List Table) : ByteArray :=
  let isHead (t : Table) : Bool := t.tag = .of "head"
  let plain := tables.map fun t => if isHead t then { t with data := withAdjustment t.data 0 } else t
  let adjustment := checksumAdjustment (.ofFile (fontOf flavor plain))
  fontOf flavor (plain.map fun t => if isHead t then { t with data := withAdjustment t.data adjustment } else t)

/-- A collection of fonts that share tables: the header of version 1, the directories, and each table once (§4.2). `head` gets the adjustment for the font that has it, whose
bytes are its directory and its tables as they are here (§5); of several fonts with one `head` the last one counts. OpenType gives the number no meaning in a collection
(`docs/open-points.md`). -/
def collectionOf (tables : List Table) (fonts : List FontEntry) : ByteArray :=
  let headerSize := 12 + 4 * fonts.length
  let (starts, start) := fonts.foldl (init := (([] : List Nat), headerSize)) fun (all, at_) f => (at_ :: all, at_ + 12 + 16 * f.tables.length)
  let places := (tables.foldl (init := (([] : List Nat), start)) fun (all, at_) t => (at_ :: all, at_ + round4 t.data.size)).1.reverse
  let directories := fonts.map fun f => directoryOf f.flavor (f.tables.map fun k => (tables[k]!, places[k]!))
  let adjustment? (k : Nat) : Option Nat := ((fonts.zip directories).reverse.find? fun (f, _) => f.tables.contains k).map fun (f, directory) =>
    -- the checksum of `head` in the directory is that without an adjustment
    let sum := f.tables.foldl (fun n j => n + (tables[j]!).checksum) (checksum (.ofFile directory))
    (0xB1B0AFBA + 0x100000000 - sum % 0x100000000) % 0x100000000
  let out := put32 (put32 (put32 .empty 0x74746366) 0x00010000) fonts.length
  let out := starts.reverse.foldl put32 out
  let out := directories.foldl (· ++ ·) out
  tables.zipIdx.foldl (init := out) fun out (t, k) =>
    let data := if t.tag = .of "head" then (adjustment? k).elim t.data (withAdjustment t.data) else t.data
    pad4 (out ++ data)

/-- A file that was taken apart. -/
structure Unpacked where
  header : Header
  /-- The font, or the collection. -/
  font : ByteArray
  metadata? : Option ByteArray := none
  private? : Option ByteArray := none
deriving Inhabited

/-- The font in a WOFF2 file (§3 to §7). With `takesAnyPadding` the bytes that fill up a block can be any, as for the decoder of the browsers. -/
def unpack (file : ByteArray) (mostBytes : Nat := 0x7FFFFFFF) (takesAnyPadding : Bool := false) : Read Unpacked := do
  let b := Bytes.ofFile file
  let header ← Header.read b
  let directory ← Directory.read b header
  -- the stream begins right behind the directories
  let stream : Block := ⟨directory.behind, header.totalCompressedSize⟩
  if stream.offset + stream.length > b.size then throw "a stream beyond the end of the file"
  mustFollow b (stream.offset + stream.length) header.extras.blocks header.extras.private?.isSome takesAnyPadding
  if !isInOrder directory.entries directory.collection?.isSome then throw "a loca table that is not behind its glyf table"
  let size := (directory.entries.map (·.size)).foldl (· + ·) 0
  if size > mostBytes then .error (.limit "bytes of a font")
  -- the size is that of the block, and what stands in it behind the stream says nothing (`docs/open-points.md`)
  let r := Compression.Brotli.decode (← b.sub stream.offset stream.length).toByteArray { output := some size }
  unless r.ended = .done do throw "a stream that cannot be decompressed"
  let parts ← partsOf r.output directory.entries
  let own := directory.entries.zip parts
  let font ← match directory.collection? with
    | none => fontWith header.flavor <$> tablesOf own
    | some (_, fonts) => do
      -- each font by itself, so that hmtx gets the glyphs of its own font; a table that several fonts have is the same for all of them
      let mut made : List (Nat × Table) := []
      for f in fonts do
        let some picked := f.tables.mapM fun k => (own[k]?).map (k, ·) | throw "a font of a collection with a table that is not there"
        let glyf? := picked.find? fun (_, e, _) => e.tag = .of "glyf"
        let loca? := picked.find? fun (_, e, _) => e.tag = .of "loca"
        if glyf?.map (·.1 + 1) ≠ loca?.map (·.1) then throw "a font of a collection with a loca table that is not that of its glyphs"
        for ((k, _), t) in picked.zip (← tablesOf (picked.map (·.2))) do
          match made.find? (·.1 = k) with
          | some (_, before) => if before.data ≠ t.data then throw "a table of a collection that its fonts need in two ways"
          | none => made := (k, t) :: made
      let tables := (List.range own.length).map fun k => ((made.find? (·.1 = k)).map (·.2)).getD { tag := (own[k]!).1.tag, data := (own[k]!).2.toByteArray, checksum := 0 }
      pure (collectionOf tables fonts)
  let metadata? ← match header.extras.metadata? with
    | some (at_, size) =>
      let r := Compression.Brotli.decode (← b.sub at_.offset at_.length).toByteArray { output := some size }
      pure (if r.ended = .done ∧ r.output.size = size then some r.output else none)
    | none => pure none
  let private? ← header.extras.private?.mapM fun at_ => return (← b.sub at_.offset at_.length).toByteArray
  return { header, font, metadata?, private? }

/-! ## Making files -/

/-- What a tool puts into the streams for a glyph. -/
structure Written where
  contours : ByteArray := .empty
  points : ByteArray := .empty
  flags : ByteArray := .empty
  glyphs : ByteArray := .empty
  composites : ByteArray := .empty
  boxes : ByteArray := .empty
  instructions : ByteArray := .empty
  boxBits : List Bool := []
  overlaps : List Bool := []
  lefts : List Int := []
deriving Inhabited

/-- Some bits as so many bytes, the first bit the highest. -/
def bytesOfBits (bits : List Bool) (size : Nat) : ByteArray :=
  let bits := bits.toArray
  (List.range size).foldl (init := ByteArray.empty) fun out k =>
    put8 out ((List.range 8).foldl (fun n j => 2 * n + if bits[8 * k + j]?.getD false then 1 else 0) 0)

/-- A glyph of a font put into the streams (§5.1): a simple one without its box if that is what its points need, a composite one always with it. One without contours has to
have a box of zeros. -/
def Written.add (w : Written) (b : Bytes) (g? : Option TrueType.GlyphDescription) : Read Written := do
  match g? with
  | none => return { w with contours := put16 w.contours 0, boxBits := false :: w.boxBits, overlaps := false :: w.overlaps, lefts := 0 :: w.lefts }
  | some g =>
    let h := g.header
    let box := [h.xMin, h.yMin, h.xMax, h.yMax]
    match g.shape with
    | .simple s =>
      if s.endPtsOfContours.isEmpty then
        if box ≠ [0, 0, 0, 0] then throw "a glyph without contours and with a box"
        return { w with contours := put16 w.contours 0, boxBits := false :: w.boxBits, overlaps := false :: w.overlaps, lefts := 0 :: w.lefts }
      let xs := s.points.toList.map (·.x)
      let ys := s.points.toList.map (·.y)
      let least (all : List Int) : Int := all.foldl min (all.head?.getD 0)
      let most (all : List Int) : Int := all.foldl max (all.head?.getD 0)
      let isOwn : Bool := box = [least xs, least ys, most xs, most ys]
      let (_, counts) := s.endPtsOfContours.toList.foldl (init := ((0 : Nat), ([] : List Nat))) fun (first, all) last => (last + 1, (last + 1 - first) :: all)
      let mut flags := w.flags
      let mut glyphs := w.glyphs
      let mut x : Int := 0
      let mut y : Int := 0
      for p in s.points do
        let some (k, t) := tripletFor? (p.x - x) (p.y - y) | throw "a point that is too far from the one before it"
        flags := put8 flags (k + if p.onCurve then 0 else 0x80)
        let v := ((p.x - x).natAbs - t.deltaX) * 2 ^ t.yBits + ((p.y - y).natAbs - t.deltaY)
        glyphs := (List.range t.bytes).foldl (fun out k => put8 out (v / 0x100 ^ (t.bytes - 1 - k))) glyphs
        x := p.x
        y := p.y
      return { w with
        contours := put16 w.contours s.endPtsOfContours.size, points := counts.reverse.foldl put255 w.points, flags
        glyphs := put255 glyphs s.instructions.size, instructions := w.instructions ++ s.instructions.toByteArray
        boxBits := (!isOwn) :: w.boxBits, boxes := if isOwn then w.boxes else box.foldl putInt16 w.boxes, overlaps := s.overlap :: w.overlaps, lefts := h.xMin :: w.lefts }
    | .composite c =>
      let (parts, _, hasInstructions) ← copyComponents b b.size 10 false .empty
      return { w with
        contours := put16 w.contours 0xFFFF, composites := w.composites ++ parts
        glyphs := if hasInstructions then put255 w.glyphs c.instructions.size else w.glyphs
        instructions := if hasInstructions then w.instructions ++ c.instructions.toByteArray else w.instructions
        boxBits := true :: w.boxBits, boxes := box.foldl putInt16 w.boxes, overlaps := false :: w.overlaps, lefts := h.xMin :: w.lefts }

/-- "Transformed glyf Table" of a font, and the smallest x of each glyph. -/
def writeGlyf (g : TrueType.Glyphs) (numGlyphs : Nat) : Read (ByteArray × List Int) := do
  let w ← (List.range numGlyphs).foldlM (init := ({} : Written)) fun w k => do w.add (← g.bytes k) (← g.get k)
  let boxes := bytesOfBits w.boxBits.reverse (bitmapSize numGlyphs) ++ w.boxes
  let hasOverlaps := w.overlaps.any id
  let streams := [w.contours, w.points, w.flags, w.glyphs, w.composites, boxes, w.instructions]
  let head := put16 (put16 (put16 (put16 .empty 0) (if hasOverlaps then 1 else 0)) numGlyphs) (if g.long then 1 else 0)
  let out := streams.foldl (fun out s => put32 out s.size) head
  let out := streams.foldl (· ++ ·) out
  return (if hasOverlaps then out ++ bytesOfBits w.overlaps.reverse (overlapSize numGlyphs) else out, w.lefts.reverse)

/-- `hmtx` without the bearings that are the smallest x of their glyphs, or none if none of its arrays can go (§5.4). -/
def writeHmtx? (m : Metrics) (numberOfHMetrics numGlyphs : Nat) (lefts : List Int) : Read (Option ByteArray) := do
  let all ← (List.range numGlyphs).mapM m.get
  let isOwn (from_ to : Nat) : Bool := ((all.zip lefts).take to |>.drop from_).all fun (a, l) => a.bearing = l
  let first := isOwn 0 numberOfHMetrics
  let second := numGlyphs > numberOfHMetrics && isOwn numberOfHMetrics numGlyphs
  if !first ∧ !second then return none
  let out := put8 .empty ((if first then 1 else 0) + if second then 2 else 0)
  let out := (all.take numberOfHMetrics).foldl (fun out a => put16 out a.advance) out
  let out := if first then out else (all.take numberOfHMetrics).foldl (fun out a => putInt16 out a.bearing) out
  return some (if second then out else (all.drop numberOfHMetrics).foldl (fun out a => putInt16 out a.bearing) out)

/-- An entry of the directory: a tag that has a number is written by it. -/
def putEntry (out : ByteArray) (e : Entry) : ByteArray :=
  let known := (knownTags.findIdx? fun t => Tag.of t = e.tag).filter (· < 63)
  let out := put8 out (known.getD 63 + 0x40 * e.transform)
  let out := if known.isNone then put32 out e.tag.code else out
  let out := putBase128 out e.origLength
  match e.transformLength? with
  | some n => putBase128 out n
  | none => out

/-- Everything of a file behind its fonts: the header, the directories, the stream, and the two other blocks at the next multiple of four each. -/
def assemble (compress : ByteArray → ByteArray) (flavor : Nat) (own : List (Entry × ByteArray)) (collection : ByteArray) (sfntSize : Nat)
    (metadata? private? : Option ByteArray) : ByteArray :=
  let stream := compress (own.foldl (fun out (_, data) => out ++ data) .empty)
  let directory := (own.map (·.1)).foldl putEntry .empty ++ collection
  let behind := headerSize + directory.size + stream.size
  let packed? := metadata?.map compress
  let metaOffset := round4 behind
  let afterMeta := match packed? with
    | some p => metaOffset + p.size
    | none => behind
  let privOffset := round4 afterMeta
  let length := match private? with
    | some p => privOffset + p.size
    | none => afterMeta
  let out := put32 (put32 (put32 .empty signature) flavor) length
  let out := put32 (put32 (put16 (put16 out own.length) 0) sfntSize) stream.size
  let out := put16 (put16 out 1) 0
  let out := match packed?, metadata? with
    | some p, some m => put32 (put32 (put32 out metaOffset) p.size) m.size
    | _, _ => put32 (put32 (put32 out 0) 0) 0
  let out := match private? with
    | some p => put32 (put32 out privOffset) p.size
    | none => put32 (put32 out 0) 0
  let out := out ++ directory ++ stream
  let out := match packed? with
    | some p => pad4 out ++ p
    | none => out
  match private? with
    | some p => pad4 out ++ p
    | none => out

/-- `head` with bit 11 of its flags, which says that the font went through this (§5). -/
def withFlag (head : ByteArray) : ByteArray :=
  if head.size < 18 then head
  else head.extract 0 16 ++ put16 .empty ((head[16]!.toNat * 0x100 + head[17]!.toNat) ||| 0x0800) ++ head.extract 18 head.size

/-- A table that stays as it is. -/
def plain (tag : Tag) (data : ByteArray) : Entry × ByteArray :=
  ({ tag, transform := if isGlyphs tag then 3 else 0, origLength := data.size }, if tag = .of "head" then withFlag data else data)

/-- The table of a font, rewritten if it is one of the three: `glyf?` are its rewritten glyphs, and `hmtx?` its rewritten metrics. -/
def entryOf (tag : Tag) (data : ByteArray) (glyf? hmtx? : Option ByteArray) : Entry × ByteArray :=
  match glyf?, hmtx? with
  | some glyf, hmtx? =>
    if tag = .of "glyf" then ({ tag, transform := 0, origLength := data.size, transformLength? := some glyf.size }, glyf)
    else if tag = .of "loca" then ({ tag, transform := 0, origLength := data.size, transformLength? := some 0 }, .empty)
    else match hmtx? with
      | some hmtx => if tag = .of "hmtx" then ({ tag, transform := 1, origLength := data.size, transformLength? := some hmtx.size }, hmtx) else plain tag data
      | none => plain tag data
  | none, _ => plain tag data

/-- The records of a font in the order of their places, without `DSIG`, which does not hold any more (§5), and with `loca` right behind `glyf` (§4.1, §5.5). -/
def recordsOf (f : Font) : List TableRecord :=
  let records := (f.tables.toList.mergeSort fun a b => a.offset ≤ b.offset).filter fun r => r.tableTag ≠ .of "DSIG"
  let isLoca (r : TableRecord) : Bool := r.tableTag = .of "loca"
  if records.any fun r => r.tableTag = .of "glyf" then
    (records.filter fun r => !isLoca r).flatMap fun r => if r.tableTag = .of "glyf" then r :: records.filter isLoca else [r]
  else records

/-- A WOFF2 file of a font (§3 to §5). `compress` is a compressor of Brotli, and `rewrites` says whether the glyphs and their metrics are written in the way of §5.1 to §5.4, after which a table can have other bytes. -/
def pack (compress : ByteArray → ByteArray) (file : ByteArray) (metadata? private? : Option ByteArray := none) (rewrites : Bool := true) : Read ByteArray := do
  let f ← Font.ofFile file
  let numGlyphs ← f.numGlyphs
  let glyphs? ← if rewrites then f.glyphs? else pure none
  let rewritten? ← glyphs?.mapM fun g => writeGlyf g numGlyphs
  let hmtx? ← match rewritten? with
    | some (_, lefts) => do writeHmtx? (← f.horizontalMetrics) (← f.hhea).numberOfHMetrics numGlyphs lefts
    | none => pure none
  let own ← (recordsOf f).mapM fun r => return entryOf r.tableTag (← f.file.sub r.offset r.length).toByteArray (rewritten?.map (·.1)) hmtx?
  let total := own.foldl (fun n (e, _) => n + round4 e.origLength) (12 + 16 * own.length)
  return assemble compress f.sfntVersion own .empty total metadata? private?

/-- A WOFF2 file of a collection (§4.2): each table that has a place of its own is there once, whoever shares it; the fonts are in their order with the places of their tables in the directory. Each pair of
`glyf` and `loca` is rewritten, and one that is shared without the other is refused. A shared `hmtx` is rewritten only if its bearings are those of the glyphs of all fonts that have it. -/
def packCollection (compress : ByteArray → ByteArray) (file : ByteArray) (metadata? private? : Option ByteArray := none) : Read ByteArray := do
  let count := (← Font.directories (.ofFile file)).size
  let fonts ← (List.range count).mapM fun k => Font.ofFile file k
  let version ← (Bytes.ofFile file).u32 4
  -- the places of the tables that each font names `glyf` and `loca` belong together in all fonts
  let place (f : Font) (tag : String) : Option Nat := (f.tables.find? (·.tableTag = .of tag)).map (·.offset)
  let pairs := fonts.map fun f => (place f "glyf", place f "loca")
  if pairs.any fun (g, l) => pairs.any fun (g', l') => (g = g') ≠ (l = l') then throw "fonts of a collection that share only one of glyf and loca"
  -- a table is known by its place; an empty one begins where the next one does, so its tag and its length count too
  let key (r : TableRecord) : Nat × Nat × Nat := (r.tableTag.code, r.offset, r.length)
  let mut own : List ((Nat × Nat × Nat) × Entry × ByteArray) := []
  for f in fonts do
    let glyphs? ← f.glyphs?
    let rewritten? ← glyphs?.mapM fun g => do writeGlyf g (← f.numGlyphs)
    -- the fonts that have the same metrics have to agree
    let sharing := fonts.filter fun other => place other "hmtx" = place f "hmtx"
    let all ← sharing.mapM fun other => do
      match ← other.glyphs? with
      | none => return none
      | some g =>
        let n ← other.numGlyphs
        writeHmtx? (← other.horizontalMetrics) (← other.hhea).numberOfHMetrics n (← writeGlyf g n).2
    let hmtx? := match all with
      | some first :: rest => if rest.all fun other => other.any (· = first) then some first else none
      | _ => none
    for r in recordsOf f do
      if !(own.any (·.1 = key r)) then
        own := own ++ [(key r, entryOf r.tableTag (← f.file.sub r.offset r.length).toByteArray (rewritten?.map (·.1)) hmtx?)]
  let entries := own.map (·.2)
  let collection := put255 (put32 .empty version) fonts.length
  let collection ← fonts.foldlM (init := collection) fun out f => do
    let records := recordsOf f
    let places ← records.mapM fun r => do
      let some k := own.findIdx? (·.1 = key r) | throw "a table of a collection that is not there"
      return k
    return places.foldl put255 (put32 (put255 out records.length) f.sfntVersion)
  let directories := fonts.foldl (fun n f => n + 12 + 16 * (recordsOf f).length) (12 + 4 * fonts.length)
  let total := entries.foldl (fun n (e, _) => n + round4 e.origLength) directories
  return assemble compress 0x74746366 entries collection total metadata? private?

end Fonts.Woff.Two
