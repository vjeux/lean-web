import Raster.Color.Skcms.Transform

/-!
# The color spaces of Skia

Skia says the colors of a picture with one transfer function for red, green and blue and a matrix to X, Y and Z under D50. This follows `src/core/SkColorSpace.cpp`, `src/core/SkColorSpacePriv.h` and `include/core/SkColorSpace.h` in the revision of Chromium 159.0.8154.112.

A space that is nearly one that has a name becomes that one (`ColorSpace.make?`), and a profile whose colors are nearly those of sRGB is sRGB (`ColorSpace.ofProfile?`): so many pictures are not changed at all.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkColorSpace.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkColorSpacePriv.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/include/core/SkColorSpace.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/modules/skcms/skcms.cc>
-/

namespace Raster.Skia

open Raster.Skcms (Profile)

/-- `SkColorSpace` -/
structure ColorSpace where
  transfer : Skcms.Transfer
  toXyz : Skcms.Matrix
deriving BEq, Inhabited

namespace ColorSpace

def srgb : ColorSpace := ⟨.srgb, .srgb⟩
def linear : ColorSpace := ⟨.linear, .srgb⟩

/-- `SkNamedGamut::kDisplayP3` and `SkNamedGamut::kRec2020` -/
def displayP3 : Skcms.Matrix := .of 0.515102 0.291965 0.157153 0.241182 0.692236 0.0665819 (-0.00104941) 0.0418818 0.784378
def rec2020 : Skcms.Matrix := .of 0.673459 0.165661 0.125100 0.279033 0.675338 0.0456288 (-0.00193139) 0.0299794 0.797162

/-- The x and y of red, green, blue and white for a number of H.273, in binary32 (`SkNamedPrimaries::cicp_table`). -/
def pointsOf? (number : Nat) : Option (List Float32) := match number with
  | 1 => some [0.64, 0.33, 0.3, 0.6, 0.15, 0.06, 0.3127, 0.329]
  | 4 => some [0.67, 0.33, 0.21, 0.71, 0.14, 0.08, 0.31, 0.316]
  | 5 => some [0.64, 0.33, 0.29, 0.60, 0.15, 0.06, 0.3127, 0.3290]
  | 6 | 7 => some [0.630, 0.340, 0.310, 0.595, 0.155, 0.070, 0.3127, 0.3290]
  | 8 => some [0.681, 0.319, 0.243, 0.692, 0.145, 0.049, 0.310, 0.316]
  | 9 => some [0.708, 0.292, 0.170, 0.797, 0.131, 0.046, 0.3127, 0.3290]
  | 10 => some [1, 0, 0, 1, 0, 0, 1 / 3, 1 / 3]
  | 11 => some [0.680, 0.320, 0.265, 0.690, 0.150, 0.060, 0.314, 0.351]
  | 12 => some [0.680, 0.320, 0.265, 0.690, 0.150, 0.060, 0.3127, 0.3290]
  | 22 => some [0.630, 0.340, 0.295, 0.605, 0.155, 0.077, 0.3127, 0.3290]
  | _ => none

/-- `SkColorSpacePrimaries::toXYZD50` -/
def ofPoints? : List Float32 → Option Skcms.Matrix
  | [rx, ry, gx, gy, bx, b, wx, wy] => Skcms.Matrix.ofPrimaries? rx ry gx gy bx b wx wy
  | _ => none

/-- `SkNamedPrimaries::GetCicp`: three matrices are written out there. -/
def gamutOf? (number : Nat) : Option Skcms.Matrix := match number with
  | 1 => some .srgb
  | 9 => some rec2020
  | 12 => some displayP3
  | _ => (pointsOf? number).bind ofPoints?

/-- PQ and HLG as `SkNamedTransferFn` has them: with the luminance of white, and for HLG that of the brightest light and a gamma. -/
def pq : Skcms.Transfer := { g := -5, a := 203, b := 0 }
def hlg : Skcms.Transfer := { g := -6, a := 203, b := 1000, c := 1.2 }

/-- `SkNamedTransferFn::GetCicp`: what screens do with these numbers, and not what cameras do. -/
def transferOf? (number : Nat) : Option Skcms.Transfer := match number with
  | 1 | 6 | 11 | 14 | 15 => some { g := 2.4 }
  | 4 => some { g := 2.2 }
  | 5 => some { g := 2.8 }
  | 7 => some { g := 2.222222222222, a := 0.899626676224, b := 0.100373323776, c := 0.25, d := 0.091286342118 }
  | 8 => some .linear
  | 13 => some .srgb
  | 16 => some pq
  | 17 => some { g := 2.6, a := 1.034080527699 }
  | 18 => some hlg
  | _ => none

/-- `xyz_almost_equal` and `transfer_fn_almost_equal` -/
def areNear (m n : Skcms.Matrix) : Bool := (m.numbers.zip n.numbers).all fun (a, b) => (a - b).abs < 0.01
def isNear (a b : Float32) : Bool := (a - b).abs < 0.001

def isNearSrgb (t : Skcms.Transfer) : Bool :=
  let s := Skcms.Transfer.srgb
  isNear s.a t.a && isNear s.b t.b && isNear s.c t.c && isNear s.d t.d && isNear s.e t.e && isNear s.f t.f && isNear s.g t.g
def isNear2Dot2 (t : Skcms.Transfer) : Bool := isNear 1 t.a && isNear 0 t.b && isNear 0 t.e && isNear 2.2 t.g && t.d ≤ 0
def isNearLinear (t : Skcms.Transfer) : Bool := isNear 1 t.a && isNear 0 t.b && isNear 0 t.e && isNear 1 t.g && t.d ≤ 0 || isNear 1 t.c && isNear 0 t.f && 1 ≤ t.d

/-- `SkColorSpace::MakeRGB` -/
def make? (t : Skcms.Transfer) (toXyz : Skcms.Matrix) : Option ColorSpace :=
  if t.kind = .invalid then none
  else if isNearSrgb t then some (if areNear toXyz .srgb then srgb else ⟨.srgb, toXyz⟩)
  else if isNear2Dot2 t then some ⟨{ g := 2.2 }, toXyz⟩
  else if isNearLinear t then some (if areNear toXyz .srgb then linear else ⟨.linear, toXyz⟩)
  else some ⟨t, toXyz⟩

/-- `SkColorSpace::MakeCICP` -/
def ofCodes? (primaries transfer : Nat) : Option ColorSpace := do make? (← transferOf? transfer) (← gamutOf? primaries)

/-- `SkColorSpace::toProfile`. The primaries of one for bright lights get the first number whose matrix is near. -/
def profile (s : ColorSpace) : Profile :=
  let isLike (number : Nat) : Bool := ((pointsOf? number).bind ofPoints?).any (areNear s.toXyz)
  let codes (transfer : Nat) : Option (Nat × Nat × Nat × Nat) := some (([1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22].find? isLike).getD 2, transfer, 0, 1)
  { Profile.ofSpace s.transfer s.toXyz with codePoints? := match s.transfer.kind with | .pq | .pqish => codes 16 | .hlg | .hlgish => codes 18 | _ => none }

/-- `skcms_252_random_bytes`: all bytes but four of them, in no order. -/
def samples : ByteArray := ⟨#[
  8, 179, 128, 204, 253, 38, 134, 184, 68, 102, 32, 138, 99, 39, 169, 215, 119, 26, 3, 223, 95, 239, 52, 132, 114, 74, 81, 234, 97, 116, 244, 205, 30, 154, 173, 12, 51, 159, 122, 153, 61, 226, 236, 178, 229, 55, 181, 220, 191,
  194, 160, 126, 168, 82, 131, 18, 180, 245, 163, 22, 246, 69, 235, 252, 57, 108, 14, 6, 152, 240, 255, 171, 242, 20, 227, 177, 238, 96, 85, 16, 211, 70, 200, 149, 155, 146, 127, 145, 100, 151, 109, 19, 165, 208, 195, 164,
  137, 254, 182, 248, 64, 201, 45, 209, 5, 147, 207, 210, 113, 162, 83, 225, 9, 31, 15, 231, 115, 37, 58, 53, 24, 49, 197, 56, 120, 172, 48, 21, 214, 129, 111, 11, 50, 187, 196, 34, 60, 103, 71, 144, 47, 203, 77, 80, 232,
  140, 222, 250, 206, 166, 247, 139, 249, 221, 72, 106, 27, 199, 117, 54, 219, 135, 118, 40, 79, 41, 251, 46, 93, 212, 92, 233, 148, 28, 121, 63, 123, 158, 105, 59, 29, 42, 143, 23, 0, 107, 176, 87, 104, 183, 156, 193,
  189, 90, 188, 65, 190, 17, 198, 7, 186, 161, 1, 124, 78, 125, 170, 133, 174, 218, 67, 157, 75, 101, 89, 217, 62, 33, 141, 228, 25, 35, 91, 230, 4, 2, 13, 73, 86, 167, 237, 84, 243, 44, 185, 66, 130, 110, 150, 142, 216, 88,
  112, 36, 224, 136, 202, 76, 94, 98, 175, 213]⟩

/-- What these bytes are in X, Y and Z, as bytes again: 84 colors, or 63 of four inks. -/
def probe? (p : Profile) : Option ByteArray := do
  let change ← Skcms.bytes? p .xyz .straight .straight
  let isInk := Skcms.isInk p
  let count := if isInk then 4 else 3
  let at_ (i : Nat) : Float32 := Skcms.ofByte (samples[i]?.getD 0)
  return (List.range (252 / count)).foldl (init := .empty) fun out i =>
    let own := change ⟨at_ (count * i), at_ (count * i + 1), at_ (count * i + 2), if isInk then at_ (4 * i + 3) else 1⟩
    ((out.push (Skcms.toByte own.r)).push (Skcms.toByte own.g)).push (Skcms.toByte own.b)

/-- `skcms_ApproximatelyEqualProfiles`: none of the bytes is more than 1 off. -/
def areAlike (p q : Profile) : Bool :=
  Skcms.isInk p == Skcms.isInk q && match probe? p, probe? q with
    | some a, some b => a.size = b.size && (List.range a.size).all fun i => let (x, y) := ((a[i]?.getD 0).toNat, (b[i]?.getD 0).toNat); x ≤ y + 1 && y ≤ x + 1
    | _, _ => false

/-- `SkColorSpace::Make`: the space that says the same as a profile, by the numbers of H.273 in it where these can be used; none where it has no single function or no matrix. Three curves that are all near that of sRGB are this one. -/
def ofProfile? (p : Profile) : Option ColorSpace := do
  let codes? := p.codePoints?.bind fun (primaries, transfer, matrix, range) => if matrix = 0 && range = 1 then some (primaries, transfer) else none
  if codes? = some (1, 11) || areAlike p .srgb then return srgb
  let toXyz ← match codes?.bind fun (n, _) => gamutOf? n with
    | some own => some own
    | none => if codes?.any (·.1 ≠ 2) then none else p.toXyz?.filter fun m => m.inverse?.isSome
  let transfer ← match codes?.bind fun (_, n) => transferOf? n with
    | some own => some own
    | none =>
      if codes?.any (·.2 ≠ 2) then none else do
        let (r, g, b) ← p.curves?
        let same? : Option Skcms.Transfer := match r, g, b with | .function r, .function g, .function b => if r == g && r == b then some r else none | _, _, _ => none
        same? <|> if [r, g, b].all (·.isUndoneBy .toSrgb) then some .srgb else none
  make? transfer toXyz

end ColorSpace

end Raster.Skia
