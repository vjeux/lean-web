import Raster.Layout
import Raster.Real.Format

/-!
# ICC profiles: the header and the tags (ICC.1:2022, 4 and 7 to 9; ICC.1:2001-04, 5.3 and 6.1 to 6.4)

A profile says what the numbers of a device mean: it has a header of 128 bytes, a table of tags, and behind it what each tag has, of a type that is said there. There are two versions of the text in use, 4 and 2,
and most images have a profile of version 2. Here both are read by one reader, and `Raster.Color.Icc.Check` has what differs between them.

`Profile.read?` gives a profile with all tags inside of its bytes, or nothing. What the tags do is in `Raster.Color.Icc.Transform`, and what a file breaks besides in `Raster.Color.Icc.Check`, for browsers take many such profiles.
-/

namespace Raster.Icc

/-! ## Numbers (4; version 2, 5.3) -/

/-- The number that four characters stand for, such as the name of a tag. [ICC.1:2022: 3.1/96; 4.15/1; ICC.1:2001-04: 5.3.11/2 to 5, 7 to 15; 6.5/12] -/
def code (own : String) : Nat := bigEndian own.toUTF8 0 4

/-- The characters of such a number. -/
def characters (n : Nat) : String := .ofList ((bigEndianBytes 4 n).data.toList.map fun b => Char.ofNat b.toNat)

/-- `s15Fixed16Number`, in two's complement (4.6; version 2, 5.3.3). -/
def fixed (data : ByteArray) (i : Nat) : Rat :=
  let n := bigEndian data i 4
  -- [ICC.1:2022: 3.1/47; 4.6/1, 3, 4; ICC.1:2001-04: 4.6/1, 2; 5.3.3/1 to 3]
  (if n < 2 ^ 31 then (n : Int) else (n : Int) - 2 ^ 32 : Int) / 65536

/-- `u8Fixed8Number` (4.9; version 2, 5.3.5). [ICC.1:2001-04: 5.3.5/1, 2] -/
def smallFixed (data : ByteArray) (i : Nat) : Rat := (bigEndian data i 2 : Rat) / 256

/-- Whether 32 bits are a `float32Number`: a number of IEEE 754 that is 0 or normalized, and no infinity (4.3). [ICC.1:2022: 4.3/1] -/
def isReal (bits : Nat) : Bool :=
  let (e, fraction) := (bits / 2 ^ 23 % 2 ^ 8, bits % 2 ^ 23)
  e ≠ 255 && (e ≠ 0 || fraction = 0)

/-- `float32Number` (4.3); none where the bits are none. -/
def real? (data : ByteArray) (i : Nat) : Option Rat :=
  let bits := bigEndian data i 4
  if isReal bits then (Real.binary32.ofBits bits).map (·.toRat) else none

/-- So many `float32Number`s, one behind the other. -/
def reals? (data : ByteArray) (i count : Nat) : Option (List Rat) := do
  guard (i + 4 * count ≤ data.size)
  (List.range count).mapM fun k => real? data (i + 4 * k)

/-- `positionNumber` (4.4): where something begins, and how many bytes it has. [ICC.1:2022: 4.4/4] -/
def position (data : ByteArray) (i : Nat) : Nat × Nat := (bigEndian data i 4, bigEndian data (i + 4) 4)

/-- Whether so many bytes are 0. What is behind the end counts as such. -/
def isZero (data : ByteArray) (i count : Nat) : Bool := (List.range count).all fun k => data[i + k]?.all (· = 0)

/-! ### What is read, and whether it keeps to the text

Some of what a text asks for decides whether there is anything to read, and the rest only whether whoever wrote it has kept to the text: bytes that have to be 0, and places that are only said twice. Whoever shows a picture goes by the first alone.
So a reader says both, and is written once. -/

/-- Something that is read, if it can be, and whether it has kept to all that was asked on the way. -/
abbrev Reading (α : Type) := StateT Bool Option α

/-- What has to be so, and without which it can be read all the same. -/
def keep (isSo : Bool) : Reading Unit := modify (· && isSo)

/-- What was read. -/
def Reading.value? {α : Type} (own : Reading α) : Option α := (own.run true).map (·.1)

/-- Whether it could be read and keeps to everything. -/
def Reading.isRight {α : Type} (own : Reading α) : Bool := (own.run true).any (·.2)

/-- `XYZNumber` (4.14; version 2, 5.3.10). [ICC.1:2022: 4.14/1; 6.3.4.2/3; ICC.1:2001-04: 5.3.10/1] -/
def point (data : ByteArray) (i : Nat) : Rat × Rat × Rat := (fixed data i, fixed data (i + 4), fixed data (i + 8))

/-- So many things, one after the other, each from the place where the one before it ends. -/
def several {α : Type} (one : Nat → Option (α × Nat)) : (count i : Nat) → Option (List α × Nat)
  | 0, i => some ([], i)
  | count + 1, i => do
    let (x, j) ← one i
    let (xs, k) ← several one count j
    return (x :: xs, k)

/-- The next place whose distance from the beginning is a multiple of 4. -/
def aligned (i : Nat) : Nat := (i + 3) / 4 * 4

/-! ## The header (7.2; version 2, 6.1) -/

/-- The fields of the header in their order (Table 17; version 2, Table 9). Names of four characters are numbers here. -/
structure Header where
  size : Nat
  /-- Who the profile was made for, among those who read profiles. -/
  preferred : Nat
  /-- The major number in the first byte, and the two others in the halves of the second one. -/
  version : Nat
  class_ : Nat
  /-- The color space of the numbers that go in, and the one that comes out: the connection space, but for a link between two devices. -/
  space : Nat
  connection : Nat
  /-- Year, month, day, hours, minutes and seconds (4.2). -/
  created : List Nat
  signature : Nat
  platform : Nat
  flags : Nat
  manufacturer : Nat
  model : Nat
  attributes : Nat
  intent : Nat
  illuminant : Rat × Rat × Rat
  creator : Nat
  /-- The bytes up to the 128th, of which version 4 has a sum in the first 16. -/
  behind : ByteArray
deriving DecidableEq

def Header.of (data : ByteArray) : Header where
  -- [ICC.1:2022: 7.2.1/2, 4, 7; 7.2.2/2; ICC.1:2001-04: 6.1/7; 6.1.1/1]
  size := bigEndian data 0 4
  -- [ICC.1:2022: 7.2.3/1; ICC.1:2001-04: 6.1/7; 6.1.2/1]
  preferred := bigEndian data 4 4
  -- [ICC.1:2001-04: 6.1/7]
  version := bigEndian data 8 4
  -- [ICC.1:2001-04: 6.1/7]
  class_ := bigEndian data 12 4
  -- [ICC.1:2022: 7.2.6/1; ICC.1:2001-04: 6.1/7, 8]
  space := bigEndian data 16 4
  -- [ICC.1:2022: 7.2.7/3; ICC.1:2001-04: 6.1/9, 10]
  connection := bigEndian data 20 4
  -- [ICC.1:2022: 4.2/1, 2, 5; 7.2.8/1; ICC.1:2001-04: 5.3.1/1, 2, 4; 6.1/11]
  created := (List.range 6).map fun k => bigEndian data (24 + 2 * k) 2
  -- [ICC.1:2001-04: 6.1/11]
  signature := bigEndian data 36 4
  -- [ICC.1:2022: 7.2.10/1; ICC.1:2001-04: 6.1/11; 6.1.7/1]
  platform := bigEndian data 40 4
  -- [ICC.1:2022: 7.2.1/8; 7.2.11/1; ICC.1:2001-04: 6.1/11, 12; 6.1.8/1]
  flags := bigEndian data 44 4
  -- [ICC.1:2022: 7.2.1/9; 7.2.12/1; ICC.1:2001-04: 6.1/13, 14]
  manufacturer := bigEndian data 48 4
  -- [ICC.1:2022: 7.2.13/1; ICC.1:2001-04: 6.1/15, 16]
  model := bigEndian data 52 4
  -- [ICC.1:2022: 7.2.1/10, 11; 7.2.14/1; ICC.1:2001-04: 6.1/17, 18; 6.1.10/1]
  attributes := bigEndian data 56 8
  -- [ICC.1:2022: 7.2.1/12; 7.2.15/1, 5; 8.6/11; ICC.1:2001-04: 6.1/19; 6.3.4.1/9]
  intent := bigEndian data 64 4
  -- [ICC.1:2022: 7.2.1/12; 7.2.16/1; ICC.1:2001-04: 6.1/20]
  illuminant := point data 68
  -- [ICC.1:2022: 7.2.1/12; 7.2.17/1; ICC.1:2001-04: 6.1/23; 6.1.12/1]
  creator := bigEndian data 80 4
  -- [ICC.1:2022: 7.2.1/12; ICC.1:2001-04: 6.1/23]
  behind := data.extract 84 128

/-- The first number of the version. [ICC.1:2022: 7.2.4/2; ICC.1:2001-04: 6.1.3/1] -/
def Header.major (own : Header) : Nat := own.version / 2 ^ 24

/-- How many channels a color space has (Table 19 and 10.10, Table 41; version 2, Tables 13 and 48): `GRAY` one, `CMYK` four, those of three names of letters three, and for the others their first character says it. -/
def channels? (space : Nat) : Option Nat :=
  let isOne (names : List String) : Bool := names.any fun name => Nat.beq space (code name)
  -- [ICC.1:2022: 10.10/72]
  if isOne ["GRAY"] then some 1
  -- [ICC.1:2022: 10.10/76; ICC.1:2001-04: 6.5.7/60; 6.5.8/62]
  else if isOne ["CMYK"] then some 4
  -- [ICC.1:2022: 3.1/97; 7.2.6/3, 5; 10.10/62 to 71, 73, 75, 77; 10.11/68 to 70; 10.12.1/20, 21; 10.13.1/20, 21; 10.16.1/8, 9; ICC.1:2001-04: 6.5.7/55 to 57, 59, 61; 6.5.8/57 to 59, 61, 63]
  else if isOne ["XYZ ", "Lab ", "Luv ", "YCbr", "Yxy ", "RGB ", "HSV ", "HLS ", "CMY "] then some 3
  -- [ICC.1:2022: 10.10/78, 79; ICC.1:2001-04: 6.5.7/58, 61; 6.5.8/60, 63]
  else (["2CLR", "3CLR", "4CLR", "5CLR", "6CLR", "7CLR", "8CLR", "9CLR", "ACLR", "BCLR", "CCLR", "DCLR", "ECLR", "FCLR"].findIdx? fun name => Nat.beq space (code name)).map (· + 2)

/-! ## The tags (7.3; version 2, 6.2) -/

/-- A line of the table: what it is called, where its data begin, counted from the beginning of the profile, and how many bytes they have. -/
structure Tag where
  signature : Nat
  offset : Nat
  size : Nat
deriving Repr, DecidableEq, Inhabited

structure Profile where
  header : Header
  tags : List Tag
  data : ByteArray
deriving DecidableEq

namespace Profile

/-- The profile that some bytes are, with every tag inside of the size that the header says. What stands behind that size is no part of it. [ICC.1:2022: 5/1; ICC.1:2001-04: 3/1] -/
def read? (data : ByteArray) : Option Profile := do
  guard (132 ≤ data.size)
  let header := Header.of data
  -- [ICC.1:2022: 7.3.1/2, 23; 7.3.2/1; ICC.1:2001-04: 6.2/2]
  let count := bigEndian data 128 4
  -- [ICC.1:2022: 7.2.9/1; 7.3.1/3; ICC.1:2001-04: 6/1, 2]
  guard (header.signature = code "acsp" && header.size ≤ data.size && 132 + 12 * count ≤ header.size)
  -- [ICC.1:2022: 7.1.1/1; 7.3.1/5, 17 to 19, 22; 7.3.3/1; 7.3.4/1; 7.3.5/1, 2; ICC.1:2001-04: 6/3; 6.2/7; 6.2.1/1; 6.2.2/1, 2; 6.2.3/1, 2]
  let tags := (List.range count).map fun k => { signature := bigEndian data (132 + 12 * k) 4, offset := bigEndian data (136 + 12 * k) 4, size := bigEndian data (140 + 12 * k) 4 }
  -- [ICC.1:2022: 7.4/2; ICC.1:2001-04: 6/4; 6.2.3/3]
  guard (tags.all fun tag => tag.offset + tag.size ≤ header.size)
  return { header, tags, data := data.extract 0 header.size }

/-- The tag of a name, the first one if there are more. -/
def tag? (own : Profile) (name : String) : Option Tag := own.tags.find? (·.signature = code name)

/-- The type that a tag says in its first four bytes (10.1; version 2, 6.5), and 0 where it has fewer. [ICC.1:2022: 9.1/2; 10.1/1; ICC.1:2001-04: 6.5/6] -/
def typeOf (own : Profile) (tag : Tag) : Nat := if 4 ≤ tag.size then bigEndian own.data tag.offset 4 else 0

/-- The data of a tag, if it has this type and as many bytes at least. -/
def found? (own : Profile) (name type : String) (least : Nat) : Option Tag := (own.tag? name).filter fun tag => least ≤ tag.size && own.typeOf tag = code type

/-- The first three numbers of a tag of `XYZType` (10.31; version 2, 6.5.26). [ICC.1:2022: 10.31/1, 3, 4; ICC.1:2001-04: 6.5.26/1] -/
def point? (own : Profile) (name : String) : Option (Rat × Rat × Rat) := (own.found? name "XYZ " 20).map fun tag => point own.data (tag.offset + 8)

/-- Whether it is of this class. -/
def isOf (own : Profile) (class_ : String) : Bool := own.header.class_ = code class_

end Profile

end Raster.Icc
