import Raster.Color.Icc.Transform

/-!
# Colors with names (ICC.1:2022, 10.17; ICC.1:2001-04, 6.5.11)

A profile of the class `nmcl` has no way from a device to the connection space, but a list: each color has a name, its place in the connection space, and maybe the numbers of a device for it.
-/

namespace Raster.Icc

open Real (Interval)

/-- A color with a name (Table 66; version 2, Table 57). [ICC.1:2022: 3.1/94; 10.17/2; ICC.1:2001-04: 6.5.11/2] -/
structure Named where
  /-- The name itself, between what all names of the list have before and behind them. -/
  name : String
  /-- Three numbers of the connection space, in parts of the largest one. [ICC.1:2022: 10.17/8; ICC.1:2001-04: 6.5.11/8] -/
  place : List Rat
  /-- Those of the device, and none where the list has none. -/
  device : List Rat
deriving Repr, DecidableEq

/-- A name in its 32 bytes: characters of ASCII, which have seven bits, and behind them a 0. What stands behind that says nothing. [ICC.1:2022: 10.17/9; ICC.1:2001-04: 6.5/11; 6.5.11/9] -/
def nameAt (data : ByteArray) (i : Nat) : Reading String := do
  guard (i + 32 ≤ data.size)
  let own := (data.extract i (i + 32)).toList.takeWhile (· ≠ 0)
  keep (own.length < 32 && own.all (· < 128))
  return .ofList (own.map fun b => Char.ofNat b.toNat)

/-- So many numbers of 16 bits, where 0 is the least and FFFFh the largest. [ICC.1:2022: 10.17/3, 28; ICC.1:2001-04: 6.5.11/3, 26] -/
def parts (data : ByteArray) (i count : Nat) : List Rat := (List.range count).map fun k => (bigEndian data (i + 2 * k) 2 : Rat) / 65535

/-- The colors of `namedColor2Type`. -/
def namedColors (tag : ByteArray) : Reading (List Named) := do
  -- [ICC.1:2022: 10.17/15; ICC.1:2001-04: 6.5.11/12]
  guard (84 ≤ tag.size && bigEndian tag 0 4 = code "ncl2")
  keep (isZero tag 4 4)
  -- [ICC.1:2022: 10.17/1, 18, 19; ICC.1:2001-04: 6.5.11/1, 14, 15]
  let (count, channels) := (bigEndian tag 12 4, bigEndian tag 16 4)
  -- [ICC.1:2022: 10.17/31, 32; ICC.1:2001-04: 6.5.11/29]
  let size := 38 + 2 * channels
  guard (84 + count * size ≤ tag.size)
  keep (tag.size = 84 + count * size)
  -- [ICC.1:2022: 10.17/20; ICC.1:2001-04: 6.5.11/16, 17]
  let before ← nameAt tag 20
  -- [ICC.1:2022: 10.17/21; ICC.1:2001-04: 6.5.11/18, 19]
  let behind ← nameAt tag 52
  (List.range count).mapM fun k => do
    let i := 84 + k * size
    -- [ICC.1:2022: 10.17/22; ICC.1:2001-04: 6.5.11/20, 21]
    let root ← nameAt tag i
    -- [ICC.1:2022: 10.17/6, 23, 27, 29, 30; ICC.1:2001-04: 6.5.11/6, 24, 25, 27, 28]
    return { name := before ++ root ++ behind, place := parts tag (i + 32) 3, device := parts tag (i + 38) channels }

namespace Profile

/-- The list of a profile that has one. [ICC.1:2022: 8.9/5; 9.2.37/3; ICC.1:2001-04: 6.3.4.4/4, 9; 6.4.27/2] -/
def named? (own : Profile) : Option (List Named) := (own.tag? "ncl2").bind fun tag => (namedColors (own.dataOf tag)).value?

/-- X, Y and Z of such a color: its numbers are X, Y and Z themselves, or L*, a* and b* as `lut16Type` has them, by what the header says of the connection space. [ICC.1:2022: 10.17/7, 24 to 26, 33, 34; ICC.1:2001-04: 6.5.11/7, 22, 23] -/
def placeOf? (own : Profile) (color : Named) (digits : Nat := 48) : Option Light :=
  (if own.header.connection = code "Lab " then Encoding.older else .xyz).decode digits (color.place.map (Real.ofRat digits))

end Profile

end Raster.Icc
