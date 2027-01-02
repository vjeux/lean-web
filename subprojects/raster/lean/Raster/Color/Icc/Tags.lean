import Raster.Color.Icc.Transform

/-!
# What else an ICC profile says (ICC.1:2022, 9.2.15, 9.2.17, 9.2.37, 10.3, 10.17 and 10.22; ICC.1:2001-04, 6.4.11, 6.4.27 and 6.5.11)

The numbers of ITU-T H.273 for the same color space, the matrix by which the white of a device became D50, and the colors that have names.
-/

namespace Raster.Icc

open Real (Interval)

/-- A color with a name (10.17, Table 66; version 2, 6.5.11, Table 57): its name between what all names have before and behind them, where it is in the connection space, and the numbers of the device for it, if it has any. [ICC.1:2022: 3.1/94] -/
structure Named where
  name : String
  /-- Three parts of the largest number. -/
  place : List Rat
  device : List Rat
deriving Repr, DecidableEq

namespace Profile

/-- The four numbers of `cicp` (10.3): primaries, transfer function, matrix, and whether all numbers are used. They say the same color space as the tables of the profile, more exactly than these can (9.2.17). [ICC.1:2022: 9.2.17/3; 10.3/1] -/
def codePoints? (own : Profile) : Option (Nat × Nat × Nat × Nat) := (own.found? "cicp" "cicp" 12).map fun tag =>
  -- [ICC.1:2022: 10.3/3]
  let at_ (k : Nat) := bigEndian own.data (tag.offset + 8 + k) 1
  -- [ICC.1:2022: 10.3/4]
  (at_ 0, at_ 1, at_ 2, at_ 3)

/-- The matrix of `chad`, row by row (9.2.15, 10.22; version 2, 6.4.11): what was measured under the light of a device becomes what it would be under D50. The tables of a profile have it in them, so a transform doesn't look at it (6.2.1). [ICC.1:2022: 10.22/2; ICC.1:2001-04: 6.5.14/2] -/
def adaptation? (own : Profile) : Option Matrix3 := (own.found? "chad" "sf32" 44).map fun tag =>
  -- [ICC.1:2022: 9.2.15/6; 10.22/1, 3; ICC.1:2001-04: 6.4.11/4; 6.5.14/1, 4]
  let at_ (k : Nat) := fixed own.data (tag.offset + 8 + 4 * k)
  -- [ICC.1:2022: 9.2.15/3, 7, 9; ICC.1:2001-04: 6.4.11/2, 5, 7]
  ⟨((at_ 0, at_ 1, at_ 2), (at_ 3, at_ 4, at_ 5), (at_ 6, at_ 7, at_ 8))⟩

/-- The white of the light that a device was measured under, by its own X, Y and Z: D50 with the matrix undone (Annex E.4.1, step 2). -/
def measuredWhite? (own : Profile) : Option (Rat × Rat × Rat) := do return (← (← own.adaptation?).inverse?).apply white

/-- The colors of `ncl2`. Each has 32 bytes for its name up to a zero byte, three numbers in 16 bits, and as many for the device as the tag says. -/
def named? (own : Profile) : Option (List Named) := do
  -- [ICC.1:2022: 10.17/15; ICC.1:2001-04: 6.5.11/12]
  let tag ← own.found? "ncl2" "ncl2" 84
  let data := own.dataOf tag
  -- [ICC.1:2022: 10.17/1, 18, 19; ICC.1:2001-04: 6.5.11/1, 14, 15]
  let (count, channels) := (bigEndian data 12 4, bigEndian data 16 4)
  guard (84 + count * (38 + 2 * channels) ≤ data.size)
  let text (i : Nat) : String := .ofList (((data.extract i (i + 32)).toList.takeWhile (· ≠ 0)).map fun b => Char.ofNat b.toNat)
  -- [ICC.1:2022: 10.17/3, 28; ICC.1:2001-04: 6.5.11/3, 26]
  let numbers (i count : Nat) : List Rat := (List.range count).map fun k => (bigEndian data (i + 2 * k) 2 : Rat) / 65535
  return (List.range count).map fun k =>
    -- [ICC.1:2022: 10.17/31, 32; ICC.1:2001-04: 6.5.11/29]
    let i := 84 + k * (38 + 2 * channels)
    -- [ICC.1:2022: 8.9/5; 9.2.37/3; 10.17/2, 6, 8, 23, 27, 29, 30; ICC.1:2001-04: 6.3.4.4/4, 9; 6.4.27/2; 6.5.11/2, 6, 8, 24, 25, 27, 28]
    { name := text 20 ++ text i ++ text 52, place := numbers (i + 32) 3, device := numbers (i + 38) channels }

/-- X, Y and Z of such a color. The tag has L*, a* and b* as `lut16Type` has them. -/
def placeOf? (own : Profile) (color : Named) (digits : Nat := 48) : Option Light :=
  -- [ICC.1:2022: 10.17/7, 24 to 26, 33, 34; ICC.1:2001-04: 6.5.11/7, 22, 23]
  (if own.header.connection = code "Lab " then Encoding.older else .xyz).decode digits (color.place.map (Real.ofRat digits))

/-- The bytes of a profile whose MD5 sum is its number (7.2.18): all of them, with zeros for the flags, the rendering intent and the number itself. -/
def hashed (own : Profile) : ByteArray :=
  let zeros (data : ByteArray) (i count : Nat) : ByteArray := data.extract 0 i ++ ⟨Array.replicate count 0⟩ ++ data.extract (i + count) data.size
  -- [ICC.1:2022: 7.2.18/3, 5]
  zeros (zeros (zeros own.data 44 4) 64 4) 84 16

/-- The number of a profile; none when it is 0, or when its version knows of none. -/
def number? (own : Profile) : Option ByteArray :=
  let number := own.header.behind.extract 0 16
  -- [ICC.1:2022: 7.2.18/6]
  if own.header.major < 4 || number.toList.all (· = 0) then none else some number

end Profile

end Raster.Icc
