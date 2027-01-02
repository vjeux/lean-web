import Raster.Color.Icc.Transform

/-!
# What else an ICC profile says (ICC.1:2022, 7.2.18, 9.2.15, 9.2.17, 10.3 and 10.22; ICC.1:2001-04, 6.4.11)

The numbers of ITU-T H.273 for the same color space, the matrix by which the white of a device became D50, and the number of a profile. The colors that have names are in `Raster.Color.Icc.Named`.
-/

namespace Raster.Icc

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

/-! ## The number of a profile (7.2.18) -/

/-- The bytes over which the sum goes: the profile with 0 for its flags, its rendering intent and its number. -/
def hashed (own : Profile) : ByteArray :=
  let without (data : ByteArray) (i count : Nat) : ByteArray := data.extract 0 i ++ ⟨.replicate count 0⟩ ++ data.extract (i + count) data.size
  -- The flags, the rendering intent, and the number.
  -- [ICC.1:2022: 7.2.18/3, 5]
  [(44, 4), (64, 4), (84, 16)].foldl (fun data (i, count) => without data i count) own.data

/-- The number of a profile. None where it is 0, for then nobody has worked it out, and in version 2, which knows nothing of it. -/
def number? (own : Profile) : Option ByteArray :=
  -- [ICC.1:2022: 7.2.18/6]
  if own.header.major ≤ 2 || isZero own.data 84 16 then none else some (own.data.extract 84 100)

/-- Whether a profile has no number, or the one that it has to have. `md5` is the MD5 of RFC 1321, which comes from whoever asks: another library has it (`Crypto.Hash.md5`), and this one needs none. [ICC.1:2022: 7.2.18/1, 2] -/
def hasItsNumber (own : Profile) (md5 : ByteArray → ByteArray) : Bool := own.number?.all (· = md5 own.hashed)

end Profile

end Raster.Icc
