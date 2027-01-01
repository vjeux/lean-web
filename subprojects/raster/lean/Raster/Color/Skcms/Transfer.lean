import Raster.Conversion

/-!
# The numbers of skcms

Chromium goes from one color space to another with skcms, which computes with binary32 numbers and has powers, logarithms and exponentials that are only near the right ones. So what it makes of a color is a few steps of 255 away from what the texts say, and
always by the same ones. This follows `modules/skcms` in the revision of Skia that Chromium 159.0.8154.112 has: `skcms.cc`, which computes with single numbers, and `src/Transform_inl.h`, which has the pixels. The two agree but for numbers that are not
finite, or far too large.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/modules/skcms/skcms.cc>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/modules/skcms/src/Transform_inl.h>
-/

namespace Raster.Skcms

/-! ## Single numbers -/

/-- A whole number as x86 cuts it: what has no place among these is the least one. -/
def cut (x : Float32) : Int32 := if -2147483648 ≤ x && x < 2147483648 then x.toInt32 else Int32.minValue

/-- `approx_log2` and `log2f_`: the exponent of a number, and a quotient for what is behind it. -/
def log2 (x : Float32) : Float32 :=
  let bits := x.toBits
  let e := bits.toInt32.toFloat32 * (1 / 8388608)
  let m := Float32.ofBits ((bits &&& 0x007fffff) ||| 0x3f000000)
  e - 124.225514990 - 1.498030302 * m - 1.725879990 / (0.3520887068 + m)

/-- The bits of a power of two before they are cut. -/
def exp2Bits (x : Float32) : Float32 :=
  let part := x - x.floor
  8388608 * (x + 121.274057500 - 1.490129070 * part + 27.728023300 / (4.84252568 - part))

/-- `approx_exp2` -/
def exp2 (x : Float32) : Float32 :=
  let y := exp2Bits x
  let y := if y < 0 then 0 else y
  .ofBits (cut (if 2139095040 < y then 2139095040 else y)).toUInt32

/-- `exp2f_` -/
def exp2Alone (x : Float32) : Float32 :=
  if 128 < x then .ofBits 0x7f800000 else if x < -127 then 0 else
    let y := exp2Bits x
    if 2147483648 ≤ y then .ofBits 0x7f800000 else if y < 0 then 0 else .ofBits (cut y).toUInt32

/-- `approx_pow` -/
def pow (x y : Float32) : Float32 := if x == 0 || x == 1 then x else exp2 (log2 x * y)

/-- `powf_` -/
def powAlone (x y : Float32) : Float32 := if x ≤ 0 then 0 else if x == 1 then 1 else exp2Alone (log2 x * y)

/-- `approx_log` and `logf_` -/
def log (x : Float32) : Float32 := 0.69314718 * log2 x

/-- `approx_exp` and `expf_` -/
def exp (x : Float32) : Float32 := exp2 (1.4426950408889634074 * x)
def expAlone (x : Float32) : Float32 := exp2Alone (1.4426950408889634074 * x)

def isFinite (x : Float32) : Bool := x * 0 == 0

/-! ## Transfer functions -/

/-- `skcms_TransferFunction`: c x + f below d, and (a x + b)^g + e from there on. With a whole number below 0 as g it is a function for bright lights, and the other six are what that one needs. -/
structure Transfer where
  g : Float32
  a : Float32 := 1
  b : Float32 := 0
  c : Float32 := 0
  d : Float32 := 0
  e : Float32 := 0
  f : Float32 := 0
deriving Inhabited

/-- Whether the seven numbers have the same bits, as a comparison of memory has it. -/
instance : BEq Transfer where
  beq s t := s.g.toBits == t.g.toBits && s.a.toBits == t.a.toBits && s.b.toBits == t.b.toBits && s.c.toBits == t.c.toBits && s.d.toBits == t.d.toBits && s.e.toBits == t.e.toBits && s.f.toBits == t.f.toBits

/-- `skcms_TFType` -/
inductive Kind where
  | invalid
  | srgbish
  | pqish
  | hlgish
  | hlgInverse
  | pq
  | hlg
deriving Repr, DecidableEq

/-- `classify` -/
def Transfer.kind (t : Transfer) : Kind :=
  if t.g < 0 then
    if t.g == -2 then .pqish
    else if t.g == -3 then .hlgish
    else if t.g == -4 then .hlgInverse
    else if t.g == -5 then if t.b == 0 && t.c == 0 && t.d == 0 && t.e == 0 && t.f == 0 then .pq else .invalid
    else if t.g == -6 then if t.d == 0 && t.e == 0 && t.f == 0 then .hlg else .invalid
    else .invalid
  else if isFinite (t.a + t.b + t.c + t.d + t.e + t.f + t.g) && 0 ≤ t.a && 0 ≤ t.c && 0 ≤ t.d && 0 ≤ t.g && 0 ≤ t.a * t.d + t.b then .srgbish
  else .invalid

/-- `tf_is_gamma` -/
def Transfer.isGamma (t : Transfer) : Bool := 0 < t.g && t.a == 1 && t.b == 0 && t.c == 0 && t.d == 0 && t.e == 0 && t.f == 0

/-- `skcms_TransferFunction_eval` -/
def Transfer.eval (t : Transfer) (x : Float32) : Float32 :=
  let sign : Float32 := if x < 0 then -1 else 1
  let x := x * sign
  match t.kind with
  | .invalid => 0
  | .srgbish => sign * (if x < t.d then t.c * x + t.f else powAlone (t.a * x + t.b) t.g + t.e)
  | .pqish => sign * powAlone ((t.a + t.b * powAlone x t.c) / (t.d + t.e * powAlone x t.c)) t.f
  | .hlgish => (t.f + 1) * sign * (if x * t.a ≤ 1 then powAlone (x * t.a) t.b else expAlone ((x - t.e) * t.c) + t.d)
  | .hlgInverse =>
    let x := x / (t.f + 1)
    sign * (if x ≤ 1 then t.a * powAlone x t.b else t.c * (0.69314718 * log2 (x - t.d)) + t.e)
  | .pq =>
    let p := powAlone x (1 / (2523 / 32))
    powAlone ((p - 107 / 128) / (2413 / 128 - 2392 / 128 * p)) (1 / (1305 / 8192))
  | .hlg => sign * (if x ≤ 0.5 then x * x / 3 else (expAlone ((x - 0.55991073) / 0.17883277) + 0.28466892) / 12)

/-- `skcms_TransferFunction_invert`; none where a function has no inverse of this form. -/
def Transfer.invert? (t : Transfer) : Option Transfer := do
  match t.kind with
  | .invalid | .pq | .hlg => none
  | .pqish => return { g := -2, a := -t.a, b := t.d, c := 1 / t.f, d := t.b, e := -t.e, f := 1 / t.c }
  | .hlgish => return { g := -4, a := 1 / t.a, b := 1 / t.b, c := 1 / t.c, d := t.d, e := t.e, f := t.f }
  | .hlgInverse => return { g := -3, a := 1 / t.a, b := 1 / t.b, c := 1 / t.c, d := t.d, e := t.e, f := t.f }
  | .srgbish =>
    let d := t.c * t.d + t.f
    let right := powAlone (t.a * t.d + t.b) t.g + t.e
    guard !(0.001953125 < (d - right).abs)
    let (c, f) := if 0 < d then (1 / t.c, -t.f / t.c) else (0, 0)
    let k := powAlone t.a (-t.g)
    let own : Transfer := { g := 1 / t.g, a := k, b := -k * t.e, c, d, e := -t.b / t.a, f }
    guard !(own.a < 0)
    let own := if own.a * own.d + own.b < 0 then { own with b := -own.a * own.d } else own
    guard (own.kind = .srgbish)
    -- What goes to 1 comes back from there, and so one of the two parts is moved.
    let one := t.eval 1
    guard (isFinite one)
    let sign : Float32 := if one < 0 then -1 else 1
    let one := one * sign
    let own := if one < own.d then { own with f := 1 - sign * own.c * one } else { own with e := 1 - sign * powAlone (own.a * one + own.b) own.g }
    guard (own.kind = .srgbish)
    return own

/-- `skcms_sRGB_TransferFunction` and `skcms_sRGB_Inverse_TransferFunction`, each with the numbers that are written there. -/
def Transfer.srgb : Transfer := { g := 2.4, a := narrow (1 / 1.055), b := narrow (0.055 / 1.055), c := narrow (1 / 12.92), d := 0.04045 }
def Transfer.toSrgb : Transfer := { g := 0.416666657, a := 1.137283325, b := -0.0, c := 12.920000076, d := 0.003130805, e := -0.054969788, f := -0.0 }

/-- `skcms_Identity_TransferFunction` -/
def Transfer.linear : Transfer := { g := 1 }

/-- `set_reference_pq_ish_trc`: PQ, whose 1 is 10,000 cd/m², in parts of the white of 203. -/
def Transfer.ofPq : Transfer :=
  let f : Float32 := 8192 / 1305
  let scale := powAlone (10000 / 203) (1 / f)
  { g := -2, a := scale * (-107 / 128), b := scale * 1, c := 32 / 2523, d := 2413 / 128, e := -2392 / 128, f }

/-- `set_sdr_hlg_ish_trc`: the inverse of HLG's transfer function, with 1 for 1. -/
def Transfer.ofHlg : Transfer := { g := -3, a := 2, b := 2, c := 1 / 0.17883277, d := 0.28466892, e := 0.55991073, f := 1 / 12 - 1 }

/-! ## Matrices -/

structure Row where
  a : Float32
  b : Float32
  c : Float32
  /-- What is added, in a `skcms_Matrix3x4`. -/
  more : Float32 := 0
deriving Inhabited

/-- `skcms_Matrix3x3` and `skcms_Matrix3x4` -/
structure Matrix where
  x : Row
  y : Row
  z : Row
deriving Inhabited

namespace Matrix

/-- Three rows of three numbers, one after the other. -/
def of (a b c d e f g h i : Float32) : Matrix := ⟨⟨a, b, c, 0⟩, ⟨d, e, f, 0⟩, ⟨g, h, i, 0⟩⟩

def numbers (m : Matrix) : List Float32 := [m.x.a, m.x.b, m.x.c, m.y.a, m.y.b, m.y.c, m.z.a, m.z.b, m.z.c]

instance : BEq Matrix where
  beq m n := (m.numbers ++ [m.x.more, m.y.more, m.z.more]).map (·.toBits) == (n.numbers ++ [n.x.more, n.y.more, n.z.more]).map (·.toBits)

def one : Matrix := of 1 0 0 0 1 0 0 0 1

/-- `skcms_Matrix3x3_concat` -/
def times (m n : Matrix) : Matrix :=
  let row (r : Row) : Row := { a := r.a * n.x.a + r.b * n.y.a + r.c * n.z.a, b := r.a * n.x.b + r.b * n.y.b + r.c * n.z.b, c := r.a * n.x.c + r.b * n.y.c + r.c * n.z.c }
  ⟨row m.x, row m.y, row m.z⟩

/-- `mv_mul` -/
def applied (m : Matrix) (v : Float32 × Float32 × Float32) : Float32 × Float32 × Float32 :=
  let row (r : Row) : Float32 := r.a * v.1 + r.b * v.2.1 + r.c * v.2.2
  (row m.x, row m.y, row m.z)

/-- `skcms_Matrix3x3_isfinite` -/
def isFinite (m : Matrix) : Bool := m.numbers.all Skcms.isFinite

/-- `skcms_Matrix3x3_invert`, in binary64. -/
def inverse? (m : Matrix) : Option Matrix := do
  let (a00, a01, a02) := (widen m.x.a, widen m.y.a, widen m.z.a)
  let (a10, a11, a12) := (widen m.x.b, widen m.y.b, widen m.z.b)
  let (b3, b4, b5) := (widen m.x.c, widen m.y.c, widen m.z.c)
  let b0 := a00 * a11 - a01 * a10
  let b1 := a00 * a12 - a02 * a10
  let b2 := a01 * a12 - a02 * a11
  let determinant := b0 * b5 - b1 * b4 + b2 * b3
  guard (determinant != 0)
  let over := 1 / determinant
  let most := widen (.ofBits 0x7f7fffff)
  guard (Skcms.isFinite (narrow over) && !(most < over) && !(over < -most))
  let (b0, b1, b2, b3, b4, b5) := (b0 * over, b1 * over, b2 * over, b3 * over, b4 * over, b5 * over)
  let own := of (narrow (a11 * b5 - a12 * b4)) (narrow (a12 * b3 - a10 * b5)) (narrow (a10 * b4 - a11 * b3)) (narrow (a02 * b4 - a01 * b5)) (narrow (a00 * b5 - a02 * b3)) (narrow (a01 * b3 - a00 * b4)) (narrow b2) (narrow (-b1)) (narrow b0)
  guard own.isFinite
  return own

/-- The matrix of `skcms_sRGB_profile`, from light to X, Y and Z under D50, in 65,536ths. -/
def srgb : Matrix :=
  let of_ (n : Nat) : Float32 := n.toFloat32 / 65536
  of (of_ 0x6FA2) (of_ 0x6299) (of_ 0x24A0) (of_ 0x38F5) (of_ 0xB785) (of_ 0x0F84) (of_ 0x0390) (of_ 0x18DA) (of_ 0xB6CF)

/-- `skcms_AdaptToXYZD50`: from X, Y and Z under a white, by its x and y, to those under D50. -/
def adapted? (x y : Float32) : Option Matrix := do
  guard (0 ≤ x && x ≤ 1 && 0 ≤ y && y ≤ 1 && y != 0)
  let cones := of 0.8951 0.2664 (-0.1614) (-0.7502) 1.7135 0.0367 0.0389 (-0.0685) 1.0296
  let back := of 0.9869929 (-0.1470543) 0.1599627 0.4323053 0.5183603 0.0492912 (-0.0085287) 0.0400428 0.9684867
  let (a, b, c) := cones.applied (x / y, 1, (1 - x - y) / y)
  let (d, e, f) := cones.applied (0.96422, 1, 0.82521)
  guard (a != 0 && b != 0 && c != 0)
  let own := back.times ((of (d / a) 0 0 0 (e / b) 0 0 0 (f / c)).times cones)
  guard own.isFinite
  return own

/-- `skcms_PrimariesToXYZD50`, from the x and y of red, green, blue and white. -/
def ofPrimaries? (rx ry gx gy bx by_ wx wy : Float32) : Option Matrix := do
  guard ([rx, ry, gx, gy, bx, by_, wx, wy].all fun v => 0 ≤ v && v ≤ 1)
  guard (wy != 0)
  let primaries := of rx gx bx ry gy by_ (1 - rx - ry) (1 - gx - gy) (1 - bx - by_)
  let (r, g, b) := (← primaries.inverse?).applied (wx / wy, 1, (1 - wx - wy) / wy)
  let own := (← adapted? wx wy).times (primaries.times (of r 0 0 0 g 0 0 0 b))
  guard own.isFinite
  return own

end Matrix

end Raster.Skcms
