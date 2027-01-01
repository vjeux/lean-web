import Raster.Conversion
import Raster.Real.Elementary
import Raster.Real.Format

/-!
# How browsers turn the samples of a PNG file into colors (spec 066 FR9, FR15)

PNG 3 says what the numbers of a file mean (§11.3.2, §13.13, §13.14), and not with which arithmetic that is computed. Each browser has its own, whose results differ by a step or more:

* Chromium 159.0.8154.112 keeps the picture with its color space and converts it when it is drawn, in Skia's raster pipeline (`SkRasterPipeline_opts.h`, `SkColorSpaceXformSteps.cpp`, `SkColorSpace.cpp`, `modules/skcms`), in binary32 with powers that are
  approximations;
* Firefox 162.0.2 has tables of libpng 1.6.59 for a gamma alone (`png.c`), and its own library `qcms` for a gamma with primaries (`iccread.rs`, `transform.rs`, `transform_util.rs`, `transform_avx.rs`);
* WebKit at 89ba57fa has the tables of the system's libpng, 1.6.40 here, and doesn't look at primaries.
-/

namespace Images.Png.Browser

open Raster (narrow widen)
open Raster.Real (Interval binary64)

/-- x to the power y as a number of binary64, for x between 0 and 1: what a C library gives, but for its last bit. -/
def power (x y : Rat) : Float :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1
  else match (Raster.Real.ofRat 90 x).pow 80 (Raster.Real.ofRat 90 y) with
    | some i => .ofBits (binary64.bitsOf (binary64.nearest i.low)).toUInt64
    | none => 0

/-- A 3 × 3 matrix by its rows. -/
abbrev Rows := Array (Array Float32)
def Rows.at_ (m : Rows) (r c : Nat) : Float32 := (m.getD r #[]).getD c 0
def Rows.of (f : (r c : Nat) → Float32) : Rows := (Array.range 3).map fun r => (Array.range 3).map (f r)

/-! ## Skia -/

namespace Skia

/-- The integer that is nearest to a number that isn't negative, the even one of two: `cvtps`. -/
def round (x : Float32) : UInt32 :=
  let low := x.floor
  let rest := x - low
  let n := low.toUInt32
  if 0.5 < rest || rest == 0.5 && n % 2 = 1 then n + 1 else n

/-- f · m + a with one rounding, and a − f · m. -/
@[inline] def mad (f m a : Float32) : Float32 := f.fma m a
@[inline] def nmad (f m a : Float32) : Float32 := (-f).fma m a

/-- `approx_log2` -/
def log2 (x : Float32) : Float32 :=
  let e := x.toBits.toFloat32 * (1 / 8388608)
  let m := Float32.ofBits ((x.toBits &&& 0x007fffff) ||| 0x3f000000)
  nmad m 1.498030302 (e - 124.225514990) - 1.725879990 / (0.3520887068 + m)

/-- `approx_pow2` -/
def pow2 (x : Float32) : Float32 :=
  let f := x - x.floor
  let y := (nmad f 1.490129070 (x + 121.274057500) + 27.728023300 / (4.84252568 - f)) * 8388608
  if y ≤ 0 then 0 else if 2139095040 ≤ y then .ofBits 0x7f800000 else .ofBits (round y)

/-- `approx_powf` -/
def pow (x y : Float32) : Float32 := if x == 0 || x == 1 then x else pow2 (log2 x * y)

/-- `skcms_TransferFunction` with its seven numbers: c x + f below d, and (a x + b)^g + e from there on. -/
structure Transfer where
  g : Float32
  a : Float32 := 1
  b : Float32 := 0
  c : Float32 := 0
  d : Float32 := 0
  e : Float32 := 0
  f : Float32 := 0
deriving Repr

def Transfer.isGammaOnly (t : Transfer) : Bool := t.a == 1 && t.b == 0 && t.c == 0 && t.d == 0 && t.e == 0 && t.f == 0

/-- `parametric`, or `gamma_` where only the exponent says something. Both keep the sign. -/
def Transfer.apply (t : Transfer) (v : Float32) : Float32 :=
  let x := v.abs
  let y := if t.isGammaOnly then pow x t.g else if x ≤ t.d then mad t.c x t.f else pow (mad t.a x t.b) t.g + t.e
  if 0x80000000 ≤ v.toBits then -y else y

/-- The transfer function of sRGB, `SkNamedTransferFn::kSRGB`, and what `skcms_TransferFunction_invert` makes of it. -/
def srgb : Transfer := { g := 2.4, a := narrow (1 / 1.055), b := narrow (0.055 / 1.055), c := narrow (1 / 12.92), d := 0.04045 }

/-- `powf_` of skcms, whose logarithm and power are like those of the pipeline but for roundings: each step has its own, and the last one is cut. -/
def skcmsPow (x y : Float32) : Float32 :=
  if x ≤ 0 then 0 else if x == 1 then 1 else
    let e := x.toBits.toFloat32 * (1 / 8388608)
    let m := Float32.ofBits ((x.toBits &&& 0x007fffff) ||| 0x3f000000)
    let l := e - 124.225514990 - 1.498030302 * m - 1.725879990 / (0.3520887068 + m)
    let z := l * y
    let f := z - z.floor
    let bits := 8388608 * (z + 121.274057500 - 1.490129070 * f + 27.728023300 / (4.84252568 - f))
    if bits ≤ 0 then 0 else .ofBits bits.toUInt32

/-- `skcms_TransferFunction_invert` for a function of this form. -/
def Transfer.invert (t : Transfer) : Transfer :=
  let d := t.c * t.d + t.f
  let (c, f) := if 0 < d then (1 / t.c, -t.f / t.c) else (0, 0)
  let k := skcmsPow t.a (-t.g)
  let own : Transfer := { g := 1 / t.g, a := k, b := -k * t.e, c, d := if 0 < d then d else 0, e := -t.b / t.a, f }
  let own := if own.a * own.d + own.b < 0 then { own with b := -own.a * own.d } else own
  let one := if 1 < t.d then t.c + t.f else skcmsPow (t.a + t.b) t.g + t.e
  if one < own.d then { own with f := 1 - own.c * one } else { own with e := 1 - skcmsPow (own.a * one + own.b) own.g }

def toSrgb : Transfer := srgb.invert

/-- `SkNamedGamut::kSRGB`: from linear sRGB to XYZ with D50 as white. -/
def srgbToXyz : Rows :=
  let of (n : Nat) : Float32 := n.toFloat32 / 65536
  #[#[of 0x6FA2, of 0x6299, of 0x24A0], #[of 0x38F5, of 0xB785, of 0x0F84], #[of 0x0390, of 0x18DA, of 0xB6CF]]

/-- `skcms_Matrix3x3_concat` -/
def times (a b : Rows) : Rows := .of fun r c => a.at_ r 0 * b.at_ 0 c + a.at_ r 1 * b.at_ 1 c + a.at_ r 2 * b.at_ 2 c

/-- `skcms_Matrix3x3_invert`, in binary64; none where there is no inverse. -/
def inverse? (m : Rows) : Option Rows := do
  let a (r c : Nat) : Float := widen (m.at_ c r)
  let b0 := a 0 0 * a 1 1 - a 0 1 * a 1 0
  let b1 := a 0 0 * a 1 2 - a 0 2 * a 1 0
  let b2 := a 0 1 * a 1 2 - a 0 2 * a 1 1
  let (b3, b4, b5) := (a 2 0, a 2 1, a 2 2)
  let determinant := b0 * b5 - b1 * b4 + b2 * b3
  guard (determinant != 0 && !determinant.isNaN)
  let over := 1 / determinant
  let (b0, b1, b2, b3, b4, b5) := (b0 * over, b1 * over, b2 * over, b3 * over, b4 * over, b5 * over)
  let own : Rows := #[
    #[narrow (a 1 1 * b5 - a 1 2 * b4), narrow (a 1 2 * b3 - a 1 0 * b5), narrow (a 1 0 * b4 - a 1 1 * b3)],
    #[narrow (a 0 2 * b4 - a 0 1 * b5), narrow (a 0 0 * b5 - a 0 2 * b3), narrow (a 0 1 * b3 - a 0 0 * b4)],
    #[narrow b2, narrow (-b1), narrow b0]]
  guard (own.all (·.all (·.isFinite)))
  return own

/-- `skcms_PrimariesToXYZD50`, from the x and y of red, green, blue and white. -/
def toXyz? (xy : Array Float32) : Option Rows := do
  let at_ (i : Nat) : Float32 := xy.getD i 0
  guard (xy.all fun v => 0 ≤ v && v ≤ 1)
  let (wx, wy) := (at_ 6, at_ 7)
  guard (wy != 0)
  let primaries : Rows := #[#[at_ 0, at_ 2, at_ 4], #[at_ 1, at_ 3, at_ 5], #[1 - at_ 0 - at_ 1, 1 - at_ 2 - at_ 3, 1 - at_ 4 - at_ 5]]
  let back ← inverse? primaries
  let by_ (m : Rows) (v : Array Float32) (r : Nat) : Float32 := m.at_ r 0 * v.getD 0 0 + m.at_ r 1 * v.getD 1 0 + m.at_ r 2 * v.getD 2 0
  let white : Array Float32 := #[wx / wy, 1, (1 - wx - wy) / wy]
  let scales := (Array.range 3).map (by_ back white)
  let diagonal (v : Array Float32) : Rows := .of fun r c => if r = c then v.getD r 0 else 0
  let own := times primaries (diagonal scales)
  let cones : Rows := #[#[0.8951, 0.2664, -0.1614], #[-0.7502, 1.7135, 0.0367], #[0.0389, -0.0685, 1.0296]]
  let fromCones : Rows := #[#[0.9869929, -0.1470543, 0.1599627], #[0.4323053, 0.5183603, 0.0492912], #[-0.0085287, 0.0400428, 0.9684867]]
  let source := (Array.range 3).map (by_ cones white)
  let target := (Array.range 3).map (by_ cones #[0.96422, 1, 0.82521])
  guard (source.all (· != 0))
  let adapted := times fromCones (times (diagonal (Array.zipWith (· / ·) target source)) cones)
  let m := times adapted own
  guard (m.all (·.all (·.isFinite)))
  return m

/-- `skcms_252_random_bytes` -/
def samples : ByteArray := ⟨#[
  8, 179, 128, 204, 253, 38, 134, 184, 68, 102, 32, 138, 99, 39, 169, 215, 119, 26, 3, 223, 95, 239, 52, 132, 114, 74, 81, 234, 97, 116, 244, 205, 30, 154, 173, 12, 51, 159, 122, 153, 61, 226, 236, 178, 229, 55, 181, 220, 191,
  194, 160, 126, 168, 82, 131, 18, 180, 245, 163, 22, 246, 69, 235, 252, 57, 108, 14, 6, 152, 240, 255, 171, 242, 20, 227, 177, 238, 96, 85, 16, 211, 70, 200, 149, 155, 146, 127, 145, 100, 151, 109, 19, 165, 208, 195, 164,
  137, 254, 182, 248, 64, 201, 45, 209, 5, 147, 207, 210, 113, 162, 83, 225, 9, 31, 15, 231, 115, 37, 58, 53, 24, 49, 197, 56, 120, 172, 48, 21, 214, 129, 111, 11, 50, 187, 196, 34, 60, 103, 71, 144, 47, 203, 77, 80, 232,
  140, 222, 250, 206, 166, 247, 139, 249, 221, 72, 106, 27, 199, 117, 54, 219, 135, 118, 40, 79, 41, 251, 46, 93, 212, 92, 233, 148, 28, 121, 63, 123, 158, 105, 59, 29, 42, 143, 23, 0, 107, 176, 87, 104, 183, 156, 193,
  189, 90, 188, 65, 190, 17, 198, 7, 186, 161, 1, 124, 78, 125, 170, 133, 174, 218, 67, 157, 75, 101, 89, 217, 62, 33, 141, 228, 25, 35, 91, 230, 4, 2, 13, 73, 86, 167, 237, 84, 243, 44, 185, 66, 130, 110, 150, 142, 216, 88,
  112, 36, 224, 136, 202, 76, 94, 98, 175, 213]⟩

/-- Colors with a transfer function and a gamut. -/
structure Space where
  transfer : Transfer
  toXyz : Rows

/-- A sample of 8 bits for a number between 0 and 1: `to_unorm`. -/
def toByte (v : Float32) : UInt8 := (round ((if v.isNaN || v ≤ 0 then 0 else if 1 ≤ v then 1 else v) * 255)).toUInt8

def sampleAt (i : Nat) : UInt8 := samples[i]?.getD 0

/-- What the 84 colors that skcms compares profiles by are in XYZ. -/
def Space.probe (s : Space) : ByteArray :=
  (List.range 84).foldl (init := .empty) fun out i =>
    let v := (List.range 3).map fun c =>
      let x := (sampleAt (3 * i + c)).toFloat32 * (1 / 255)
      if s.transfer.isGammaOnly then skcmsPow x s.transfer.g
      else if x < s.transfer.d then s.transfer.c * x + s.transfer.f else skcmsPow (s.transfer.a * x + s.transfer.b) s.transfer.g + s.transfer.e
    (List.range 3).foldl (init := out) fun out r => out.push (toByte (mad (v.getD 0 0) (s.toXyz.at_ r 0) (mad (v.getD 1 0) (s.toXyz.at_ r 1) (v.getD 2 0 * s.toXyz.at_ r 2))))

/-- `skcms_ApproximatelyEqualProfiles` with sRGB: nowhere more than 1 off. -/
def Space.isLikeSrgb (s : Space) : Bool :=
  let (a, b) := (s.probe, { transfer := srgb, toXyz := srgbToXyz : Space }.probe)
  (List.range a.size).all fun i => let (p, q) := ((a[i]?.getD 0).toNat, (b[i]?.getD 0).toNat); p ≤ q + 1 && q ≤ p + 1

/-- `SkColorSpace::Make`: none for what is taken as sRGB. A gamma near 2.2 or 1 is that, and primaries near those of sRGB with a gamma of 1 are these. -/
def Space.ofGamma? (gamma : Float32) (toXyz : Rows) : Option Space :=
  let own : Space := { transfer := { g := 1 / gamma }, toXyz }
  let near (a b : Float32) : Bool := (a - b).abs < 0.001
  if own.isLikeSrgb then none
  else if near own.transfer.g 2.2 then some { own with transfer := { g := 2.2 } }
  else if near own.transfer.g 1 then
    some { transfer := { g := 1 }, toXyz := if (List.range 9).all fun i => (toXyz.at_ (i / 3) (i % 3) - srgbToXyz.at_ (i / 3) (i % 3)).abs < 0.01 then srgbToXyz else toXyz }
  else some own

/-- A conversion to sRGB, as the pipeline does it with four samples of 8 bits. A picture with transparency gets its colors multiplied by alpha at the end. -/
def Space.convert (s : Space) (isOpaque : Bool) : UInt8 → UInt8 → UInt8 → UInt8 → UInt8 × UInt8 × UInt8 :=
  let isSame := s.toXyz == srgbToXyz
  let m : Rows := if isSame then #[] else ((inverse? srgbToXyz).map (times · s.toXyz)).getD #[]
  let isLinear := s.transfer.isGammaOnly && s.transfer.g == 1
  let linear (v : Float32) : Float32 := if isLinear then v else s.transfer.apply v
  let of (v : UInt8) : Float32 := v.toFloat32 * (1 / 255)
  let all (r g b : Float32) : Float32 × Float32 × Float32 :=
    let (r, g, b) := (linear r, linear g, linear b)
    let (r, g, b) := if isSame then (r, g, b) else
      (mad r (m.at_ 0 0) (mad g (m.at_ 0 1) (b * m.at_ 0 2)), mad r (m.at_ 1 0) (mad g (m.at_ 1 1) (b * m.at_ 1 2)), mad r (m.at_ 2 0) (mad g (m.at_ 2 1) (b * m.at_ 2 2)))
    (toSrgb.apply r, toSrgb.apply g, toSrgb.apply b)
  fun r g b a =>
    if isOpaque then let (r, g, b) := all (of r) (of g) (of b); (toByte r, toByte g, toByte b)
    else if a = 0 then (0, 0, 0)
    else
      let alpha := of a
      let (r, g, b) := all (of r) (of g) (of b)
      (toByte (r * alpha), toByte (g * alpha), toByte (b * alpha))

end Skia

/-! ## libpng's gamma -/

namespace Libpng

/-- `floor (x + .5)` of a quotient. -/
def rounded (x : Rat) : Int := (x + 1 / 2).floor

/-- Whether a product of gammas is far enough from 1 to be corrected, in 100,000ths: `png_gamma_significant`. -/
def isSignificant (gamma : Int) : Bool := gamma < 95000 || 105000 < gamma

/-- Whether samples of a file with this gamma are changed for a screen with 2.2: `png_gamma_threshold`. -/
def isCorrected (file : Nat) : Bool := isSignificant (rounded (mkRat (220000 * file) 100000))

/-- The samples of 8 bits for a screen with a gamma of 2.2: `png_build_8bit_table`. -/
def bytes (file : Nat) : ByteArray :=
  let y := mkRat (rounded (mkRat (10 ^ 15) (220000 * file))) 100000
  let isOne := !isSignificant (rounded (mkRat (10 ^ 15) (220000 * file)))
  ⟨(Array.range 256).map fun (v : Nat) => if isOne || v = 0 || v = 255 then v.toUInt8 else (255 * power (mkRat v 255) y + 0.5).floor.toUInt8⟩

/-- Samples of 16 bits for it, by their highest bits, as many as the chunk `sBIT` says and 8 to 11: `png_build_16to8_table`. The first is how many of the lowest bits don't count. In 1.6.59 the power is the quotient of 1 and the rounded one of `bytes`, and
in 1.6.40 the product of the two gammas. -/
def words (isNew : Bool) (file significant : Nat) : Nat × ByteArray :=
  let shift := min 8 (max 5 (if 0 < significant ∧ significant < 16 then 16 - significant else 0))
  let size := 2 ^ (16 - shift)
  let y := mkRat (if isNew then rounded (mkRat (10 ^ 10) (rounded (mkRat (10 ^ 15) (220000 * file))).natAbs) else rounded (mkRat (file * 220000) 100000)) 100000
  let bounds : Array Nat := (Array.range 255).map fun (i : Nat) =>
    let value := 257 * i + 128
    ((65535 * power (mkRat value 65535) y + 0.5).floor.toUInt32.toNat * (size - 1) + 32768) / 65535 + 1
  let go := (bounds.foldl (init := (ByteArray.emptyWithCapacity size, 0)) fun (out, i) bound => (fill i.toUInt8 (min bound size - out.size) out, i + 1)).1
  (shift, fill 255 (size - go.size) go)
where
  fill (v : UInt8) : Nat → ByteArray → ByteArray
    | 0, out => out
    | n + 1, out => fill v n (out.push v)

end Libpng

/-! ## qcms -/

namespace Qcms

/-- `Matrix::invert`, in binary32 but for its last step. -/
def inverse? (m : Rows) : Option Rows :=
  let a := m.at_
  let det := a 0 0 * a 1 1 * a 2 2 + a 0 1 * a 1 2 * a 2 0 + a 0 2 * a 1 0 * a 2 1 - a 0 0 * a 1 2 * a 2 1 - a 0 1 * a 1 0 * a 2 2 - a 0 2 * a 1 1 * a 2 0
  if det == 0 then none else
    let over := widen (1 / det)
    let high : Nat → Nat := fun | 2 => 1 | _ => 2
    let low : Nat → Nat := fun | 0 => 1 | _ => 0
    some (.of fun j i =>
      let p := widen (a (high i) (high j) * a (low i) (low j) - a (high i) (low j) * a (low i) (high j))
      narrow (over * if (i + j) % 2 = 1 then -p else p))

/-- `Matrix::multiply` -/
def times (a b : Rows) : Rows := .of fun r c => narrow (widen (a.at_ r 0 * b.at_ 0 c) + widen (a.at_ r 1 * b.at_ 1 c) + widen (a.at_ r 2 * b.at_ 2 c))

def eval (m : Rows) (v : Array Float32) : Array Float32 := (Array.range 3).map fun r => m.at_ r 0 * v.getD 0 0 + m.at_ r 1 * v.getD 1 0 + m.at_ r 2 * v.getD 2 0

/-- `set_rgb_colorants`: from linear colors to XYZ with D50 as white, as a profile says it, in 65,536ths. The x and y are those of red, green, blue and white. -/
def colorants? (xy : Array Float) : Option Rows := do
  let at_ (i : Nat) : Float := xy.getD i 0
  let (xn, yn) := (at_ 6, at_ 7)
  guard (yn != 0)
  let z (i : Nat) : Float := 1 - at_ (2 * i) - at_ (2 * i + 1)
  let primaries : Rows := #[#[narrow (at_ 0), narrow (at_ 2), narrow (at_ 4)], #[narrow (at_ 1), narrow (at_ 3), narrow (at_ 5)], #[narrow (z 0), narrow (z 1), narrow (z 2)]]
  let scales := eval (← inverse? primaries) #[narrow (xn / yn), 1, narrow ((1 - xn - yn) / yn)]
  let scale (i : Nat) : Float := widen (scales.getD i 0)
  let own : Rows := #[(Array.range 3).map fun i => narrow (scale i * at_ (2 * i)), (Array.range 3).map fun i => narrow (scale i * at_ (2 * i + 1)), (Array.range 3).map fun i => narrow (scale i * z i)]
  let cones : Rows := #[#[0.8951, 0.2664, -0.1614], #[-0.7502, 1.7135, 0.0367], #[0.0389, -0.0685, 1.0296]]
  let source := eval cones #[narrow (xn / yn), 1, narrow ((1 - xn - yn) / yn)]
  let target := eval cones #[0.9642, 1, 0.8249]
  let cone : Rows := .of fun r c => if r = c then target.getD r 0 / source.getD r 0 else 0
  let m := times (times (← inverse? cones) (times cone cones)) own
  return .of fun r c =>
    let v := widen (m.at_ r c) * 65536
    (if v < 0 then -(-v).floor else v.floor).toInt32.toInt |> fun n => Float32.ofInt n / 65536

/-- `build_sRGB_gamma_table` with 1,024 numbers of 16 bits. -/
def curve (_ : Unit) : Array Nat := (Array.range 1024).map fun (i : Nat) =>
  let x := i.toFloat / 1023
  let y := if 0.04045 ≤ x then power ((mkRat i 1023 * 1000 + 55) / 1055) (12 / 5) else x / 12.92
  (min 65535 (y * 65535 + 0.5)).floor.toUInt32.toNat

/-- `lut_interp_linear16` -/
def between (table : Array Nat) (v : Nat) : Nat :=
  let value := v * (table.size - 1)
  (table.getD ((value + 65534) / 65535) 0 * (value % 65535) + table.getD (value / 65535) 0 * (65535 - value % 65535)) / 65535

/-- `lut_inverse_interp16`: where a table has a number. -/
def find (table : Array Nat) (value : Nat) : Nat :=
  let length := table.size
  let zeros := ((List.range (length - 1)).find? fun i => table.getD i 0 ≠ 0).getD (length - 1)
  if zeros = 0 && value = 0 then 0 else
    let poles := ((List.range (length - 1)).find? fun i => table.getD (length - 1 - i) 0 ≠ 65535).getD (length - 1)
    if (1 < zeros || 1 < poles) && value = 0 then 0 else
      let l : Int := if 1 < zeros then (zeros - 1) * 65535 / (length - 1) - 1 else 1
      let r : Int := if 1 < poles then (length - 1 - poles) * 65535 / (length - 1) + 1 else 65536
      if r ≤ l then 0 else
        match search table value 18 l r 0 with
        | .inl found => found
        | .inr x =>
          let place := (length - 1).toFloat * ((x - 1).toFloat / 65535)
          let (low, high) := (place.floor.toUInt32.toNat, place.ceil.toUInt32.toNat)
          if low = high then x else
            let (y0, y1) := ((table.getD low 0).toFloat, (table.getD high 0).toFloat)
            let x0 := 65535 * low.toFloat / (length - 1).toFloat
            let x1 := 65535 * high.toFloat / (length - 1).toFloat
            let a := (y1 - y0) / (x1 - x0)
            let b := y0 - a * x0
            if a.abs < 0.01 then x else
              let f := (value.toFloat - b) / a
              if f < 0 then 0 else if 65535 ≤ f then 65535 else (f + 0.5).floor.toUInt32.toNat
where
  search (table : Array Nat) (value : Nat) : (fuel : Nat) → (l r : Int) → (last : Nat) → Nat ⊕ Nat
    | 0, _, _, last => .inr last
    | fuel + 1, l, r, last =>
      if r ≤ l then .inr last else
        let x := (l + r) / 2
        let found := between table (x - 1).toNat
        if found = value then .inl (x - 1).toNat
        else if value < found then search table value fuel l (x - 1) x.toNat else search table value fuel (x + 1) r x.toNat

/-- The bytes of sRGB for 8,192 steps of light: `compute_precache_lut` of the table turned around. -/
def output : Thunk ByteArray := Thunk.mk fun _ =>
  let table := curve ()
  let back := (Array.range 1024).map fun i => find table (i.toFloat * 65535 / 1023 + 0.5).floor.toUInt32.toNat
  ⟨(Array.range 8192).map fun v =>
    let value := v * 1023
    ((back.getD ((value + 8190) / 8191) 0 * (value % 8191) + back.getD (value / 8191) 0 * (8191 - value % 8191) + 8191 * 65535 / 255 / 2) / (8191 * 65535 / 255)).toUInt8⟩

/-- The white of sRGB here, from a temperature of 6,504 K, and its primaries (`white_point_from_temp`). -/
def srgbPoints : Array Float :=
  let t : Float := 6504
  let x := -4.6070 * (1e9 / (t * t * t)) + 2.9678 * (1e6 / (t * t)) + 0.09911 * (1e3 / t) + 0.244063
  #[0.64, 0.33, 0.3, 0.6, 0.15, 0.06, x, -3.0 * (x * x) + 2.87 * x - 0.275]

/-- A conversion to sRGB of colors with these primaries and this gamma (`qcms_transform_data_template_lut_avx`); none where a matrix has no inverse. -/
def convert? (xy : Array Float) (gamma : Float) : Option (UInt8 → UInt8 → UInt8 → UInt8 × UInt8 × UInt8) := do
  let own ← colorants? xy
  let m := times (← inverse? (← colorants? srgbPoints)) own
  guard (m.all (·.all (!·.isNaN)))
  let exponent := narrow (1 / gamma)
  let steps : Nat := if 255.99609375 < exponent then 65535 else if exponent < 0 then 0 else (exponent * 256 + 0.5).floor.toUInt32.toNat
  let input : Array Float32 := (Array.range 256).map fun (i : Nat) => if steps = 0 then 1 else narrow (power (mkRat i 255) (mkRat steps 256))
  let table := output.get
  let out (r : Nat) (x y z : Float32) : UInt8 :=
    let v := x * m.at_ r 0 + (y * m.at_ r 1 + z * m.at_ r 2)
    let v := if v.isNaN || v ≤ 0 then 0 else if 0.9998779296875 < v then 0.9998779296875 else v
    table[(Skia.round (v * 8192)).toNat]?.getD 0
  return fun r g b =>
    let (x, y, z) := (input.getD r.toNat 0, input.getD g.toNat 0, input.getD b.toNat 0)
    (out 0 x y z, out 1 x y z, out 2 x y z)

end Qcms

end Images.Png.Browser
