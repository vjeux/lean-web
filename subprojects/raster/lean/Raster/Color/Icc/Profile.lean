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

/-- The number that four characters stand for, such as the name of a tag. -/
def code (own : String) : Nat := bigEndian own.toUTF8 0 4

/-- The characters of such a number. -/
def characters (n : Nat) : String := .ofList ((bigEndianBytes 4 n).data.toList.map fun b => Char.ofNat b.toNat)

/-- `s15Fixed16Number`, in two's complement (4.6; version 2, 5.3.3). -/
def fixed (data : ByteArray) (i : Nat) : Rat :=
  let n := bigEndian data i 4
  (if n < 2 ^ 31 then (n : Int) else (n : Int) - 2 ^ 32 : Int) / 65536

/-- `u8Fixed8Number` (4.9; version 2, 5.3.5). -/
def smallFixed (data : ByteArray) (i : Nat) : Rat := (bigEndian data i 2 : Rat) / 256

/-- `float32Number` (4.3); none for an infinity and for what is no number. -/
def real? (data : ByteArray) (i : Nat) : Option Rat := (Real.binary32.ofBits (bigEndian data i 4)).map (·.toRat)

/-- `XYZNumber` (4.14; version 2, 5.3.10). -/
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
  size := bigEndian data 0 4
  preferred := bigEndian data 4 4
  version := bigEndian data 8 4
  class_ := bigEndian data 12 4
  space := bigEndian data 16 4
  connection := bigEndian data 20 4
  created := (List.range 6).map fun k => bigEndian data (24 + 2 * k) 2
  signature := bigEndian data 36 4
  platform := bigEndian data 40 4
  flags := bigEndian data 44 4
  manufacturer := bigEndian data 48 4
  model := bigEndian data 52 4
  attributes := bigEndian data 56 8
  intent := bigEndian data 64 4
  illuminant := point data 68
  creator := bigEndian data 80 4
  behind := data.extract 84 128

/-- The first number of the version. -/
def Header.major (own : Header) : Nat := own.version / 2 ^ 24

/-- How many channels a color space has (Table 19 and 10.10, Table 41; version 2, Tables 13 and 48): `GRAY` one, `CMYK` four, those of three names of letters three, and for the others their first character says it. -/
def channels? (space : Nat) : Option Nat :=
  let isOne (names : List String) : Bool := names.any fun name => Nat.beq space (code name)
  if isOne ["GRAY"] then some 1
  else if isOne ["CMYK"] then some 4
  else if isOne ["XYZ ", "Lab ", "Luv ", "YCbr", "Yxy ", "RGB ", "HSV ", "HLS ", "CMY "] then some 3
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

/-- The profile that some bytes are, with every tag inside of the size that the header says. What stands behind that size is no part of it. -/
def read? (data : ByteArray) : Option Profile := do
  guard (132 ≤ data.size)
  let header := Header.of data
  let count := bigEndian data 128 4
  guard (header.signature = code "acsp" && header.size ≤ data.size && 132 + 12 * count ≤ header.size)
  let tags := (List.range count).map fun k => { signature := bigEndian data (132 + 12 * k) 4, offset := bigEndian data (136 + 12 * k) 4, size := bigEndian data (140 + 12 * k) 4 }
  guard (tags.all fun tag => tag.offset + tag.size ≤ header.size)
  return { header, tags, data := data.extract 0 header.size }

/-- The tag of a name, the first one if there are more. -/
def tag? (own : Profile) (name : String) : Option Tag := own.tags.find? (·.signature = code name)

/-- The type that a tag says in its first four bytes (10.1; version 2, 6.5). -/
def typeOf (own : Profile) (tag : Tag) : Nat := bigEndian own.data tag.offset 4

/-- The data of a tag, if it has this type and as many bytes at least. -/
def found? (own : Profile) (name type : String) (least : Nat) : Option Tag := (own.tag? name).filter fun tag => least ≤ tag.size && own.typeOf tag = code type

/-- The first three numbers of a tag of `XYZType` (10.31; version 2, 6.5.26). -/
def point? (own : Profile) (name : String) : Option (Rat × Rat × Rat) := (own.found? name "XYZ " 20).map fun tag => point own.data (tag.offset + 8)

/-- Whether it is of this class. -/
def isOf (own : Profile) (class_ : String) : Bool := own.header.class_ = code class_

end Profile

end Raster.Icc
