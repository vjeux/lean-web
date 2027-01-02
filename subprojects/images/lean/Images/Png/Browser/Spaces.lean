/- Ported from libpng 1.6.40, and under its license, which is in `spec-data/libpng/1.6.40/LICENSE.md`. -/
import Compression.Adler32
import Compression.Crc32
import Images.Png.Browser.Gamma
import Images.Png.Browser.Libpng

/-!
# The color space of a PNG file as libpng 1.6.40 has it, for WebKit (spec 066 FR13, FR15)

Version 1.6.40 wants the chunks about colors to go together (`png.c`, `pngrutil.c`): one that contradicts another, or that can't be, spoils all of them. 1.6.59 has nothing of this any more.
-/

namespace Images.Png.Browser.Libpng

open Images.Gen.Png
open Compression
open Raster (bigEndian)

-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L2257-L2304
/-- `png_sRGB_checks`: the Adler-32, the CRC-32, the length, the field with the MD5 and the rendering intent of seven profiles for sRGB that libpng 1.6.40 knows, four of ICC and three of HP and Microsoft. -/
def known : List (UInt32 × UInt32 × Nat × Nat × Nat) := [
  (0x0a3fd9f6, 0x3b8772b9, 3048, 0x29f83ddeaff255ae7842fae4ca83390d, 0), (0x4909e5e1, 0x427ebb21, 3052, 0xc95bd637e95d8a3b0df38f99c1320389, 1),
  (0xfd2144a1, 0x306fd8ae, 60988, 0xfc66337837e2886bfd72e9838228f1b8, 0), (0x209c35d2, 0xbbef7812, 60960, 0x34562abf994ccd066d2c5721d0d68c5d, 0),
  (0xa054d762, 0x5d5129ce, 3024, 0, 1), (0xf784f3fb, 0x182ea552, 3144, 0, 0), (0x0398f3fc, 0xf29e526d, 3144, 0, 1)]

-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L2307-L2425
/-- `png_compare_ICC_profile_with_sRGB` -/
def isSrgb (profile : ByteArray) : Bool :=
  known.any fun (adler, crc, length, md5, intent) => profile.size = length && bigEndian profile 84 16 = md5 && bigEndian profile 64 4 = intent && Adler32.of profile == adler && Crc32.of profile == crc

/-- What the chunks about colors say together, as libpng 1.6.40 has it for WebKit: one that contradicts another or that can't be spoils all that come behind it, and the profile. A gamma that was there before stays (`png_get_gAMA`). -/
structure Together where
  isSpoiled : Bool := false
  gamma : Option Nat := none
  hasGamma : Bool := false
  hasPoints : Bool := false
  isSrgb : Bool := false
  profile? : Option ByteArray := none

-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L3349-L3461
/-- a · b / c, rounded: `png_muldiv`. -/
def mulDiv (a b c : Int) : Int := if c = 0 then 0 else Libpng.rounded (mkRat (a * b * c.sign) c.natAbs)

-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L1233-L1638
/-- Whether libpng can turn the points of `cHRM` into XYZ and back: `png_colorspace_check_xy`. -/
def arePoints (xy : Array Nat) : Bool := Id.run do
  let v (i : Nat) : Int := xy.getD i 0
  let (wx, wy, rx, ry, gx, gy, bx, b) := (v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7)
  let one : Int := 100000
  if [(rx, ry), (gx, gy), (bx, b), (wx, wy)].any (fun (x, y) => one < x || one - x < y) || wy < 5 then return false
  let denominator := mulDiv (gx - bx) (ry - b) 7 - mulDiv (gy - b) (rx - bx) 7
  let red := mulDiv wy denominator (mulDiv (gx - bx) (wy - b) 7 - mulDiv (gy - b) (wx - bx) 7)
  if red ≤ wy then return false
  let green := mulDiv wy denominator (mulDiv (ry - b) (wx - bx) 7 - mulDiv (rx - bx) (wy - b) 7)
  if green ≤ wy then return false
  let over (x : Int) : Int := Libpng.rounded (mkRat (10 ^ 10) x.natAbs)
  let blue := over wy - over red - over green
  if blue ≤ 0 then return false
  let xyz (x y : Int) (f : Int → Int) : Int × Int × Int := (f x, f y, f (one - x - y))
  let all := [xyz rx ry (mulDiv · one red), xyz gx gy (mulDiv · one green), xyz bx b (mulDiv · blue one)]
  let back (c : Int × Int × Int) : Int × Int := let d := c.1 + c.2.1 + c.2.2; (mulDiv c.1 one d, mulDiv c.2.1 one d)
  let white := all.foldl (fun (x, y, z) c => (x + c.1, y + c.2.1, z + c.2.2)) ((0, 0, 0) : Int × Int × Int)
  let near (a b : Int × Int) : Bool := (a.1 - b.1).natAbs ≤ 5 && (a.2 - b.2).natAbs ≤ 5
  return near (back (all.getD 0 default)) (rx, ry) && near (back (all.getD 1 default)) (gx, gy) && near (back (all.getD 2 default)) (bx, b) && near (back white) (wx, wy)

-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L1070-L1166
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L1672-L1754
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L1872-L1957
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L2428-L2464
/-- The same with one chunk more. -/
def Together.add (h : Header) (own : Together) (c : Found) : Together :=
  if own.isSpoiled then own else match nameOf c.type with
  | "gAMA" =>
    let v := bigEndian c.data 0 4
    if c.length ≠ 4 then own
    else if v < 16 || 625000000 < v || own.hasGamma then { own with isSpoiled := true }
    else if own.isSrgb && isSignificant (mulDiv 45455 100000 v) then own
    else { own with gamma := some v, hasGamma := true }
  | "cHRM" =>
    let points := numbersFrom c.data
    -- Those of sRGB, where its chunk was before.
    let isNear := (points.toList.zip [31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000]).all fun (a, b) => a ≤ b + 100 && b ≤ a + 100
    if c.length ≠ 32 || points.any (2 ^ 31 ≤ ·) then own
    else if own.hasPoints || !arePoints points || own.isSrgb && !isNear then { own with isSpoiled := true } else { own with hasPoints := true }
  | "sRGB" => if c.length ≠ 1 then own else if own.isSrgb || 3 < byteAt c.data 0 then { own with isSpoiled := true } else { own with gamma := some 45455, isSrgb := true }
  | "iCCP" =>
    if c.length < 14 then own
    -- "too many profiles"
    else if own.isSrgb then { own with isSpoiled := true }
    else if !hasProfile c.data then own
    else match Libpng.profile? h (10 ^ 9) c.data with
      | none => { own with isSpoiled := true }
      | some profile => if Libpng.isSrgb profile then { own with profile? := some profile, gamma := some 45455, isSrgb := true } else { own with profile? := some profile }
  | _ => own

-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrutil.c#L912-L1096
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrutil.c#L1119-L1634
/-- The same for the chunks of a file in front of its image data, of which those behind a palette count for nothing, also in a gray image, which may have none. -/
def Together.of (own : Begun) : Together :=
  let early := own.front.takeWhile fun c => nameOf c.type ≠ "PLTE"
  (early.filter fun c => c.isRight || nameOf c.type = "iCCP").foldl (Together.add own.header) {}

end Images.Png.Browser.Libpng
