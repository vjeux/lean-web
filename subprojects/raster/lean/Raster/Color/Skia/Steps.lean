import Raster.Color.Skia.Space

/-!
# From one color space to another, as Skia does it

`SkColorSpaceXformSteps` says which steps are needed from one color space to another, and the raster pipeline does them (`src/core/SkColorSpaceXformSteps.cpp`, `src/opts/SkRasterPipeline_opts.h`, in the revision of Chromium 159.0.8154.112). Its powers
are only near the right ones, like those of skcms, but they aren't the same: these stages are built for processors that multiply and add with one rounding, and they round where skcms cuts.

Colors can be outside of 0 to 1 on the way, and a light below 0 keeps its sign.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkColorSpaceXformSteps.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/opts/SkRasterPipeline_opts.h>
-/

namespace Raster.Skia

open Raster.Skcms (Pixel signed)

/-- The integer that is nearest to a number that isn't negative, the even one of two: `cvtps`. -/
def round (x : Float32) : UInt32 :=
  let low := x.floor
  let rest := x - low
  let n := low.toUInt32
  if 0.5 < rest || rest == 0.5 && n % 2 = 1 then n + 1 else n

namespace Pipeline

/-- f · m + a with one rounding, and a − f · m. -/
@[inline] def mad (f m a : Float32) : Float32 := f.fma m a
@[inline] def nmad (f m a : Float32) : Float32 := (-f).fma m a

/-- `approx_log2` -/
def log2 (x : Float32) : Float32 :=
  let e := x.toBits.toInt32.toFloat32 * (1 / 8388608)
  let m := Float32.ofBits ((x.toBits &&& 0x007fffff) ||| 0x3f000000)
  nmad m 1.498030302 (e - 124.225514990) - 1.725879990 / (0.3520887068 + m)

/-- `approx_pow2` -/
def pow2 (x : Float32) : Float32 :=
  let f := x - x.floor
  let y := (nmad f 1.490129070 (x + 121.274057500) + 27.728023300 / (4.84252568 - f)) * 8388608
  if 0 < y then if 2139095040 ≤ y then .ofBits 0x7f800000 else .ofBits (round y) else 0

/-- `approx_powf` -/
def pow (x y : Float32) : Float32 := if x == 0 || x == 1 then x else pow2 (log2 x * y)

/-- A function with the stage that it gets: `gamma_`, `parametric`, `PQish`, `HLGish` or `HLGinvish` (`appendTransferFunction`). -/
structure Stage where
  transfer : Skcms.Transfer
  kind : Skcms.Kind := transfer.kind
  isGamma : Bool := transfer.a == 1 && transfer.b == 0 && transfer.c == 0 && transfer.d == 0 && transfer.e == 0 && transfer.f == 0

def Stage.run (s : Stage) (x : Float32) : Float32 :=
  let t := s.transfer
  match s.kind with
  | .pqish => signed x fun x =>
    let over := mad t.b (pow x t.c) t.a
    pow ((if 0 < over then over else 0) / mad t.e (pow x t.c) t.d) t.f
  | .hlgish => (t.f + 1) * signed x fun x => if x * t.a ≤ 1 then pow (x * t.a) t.b else pow2 (1.4426950408889634074 * ((x - t.e) * t.c)) + t.d
  | .hlgInverse => signed x fun x => let x := x / (t.f + 1); if x ≤ 1 then t.a * pow x t.b else t.c * (0.69314718 * log2 (x - t.d)) + t.e
  | _ =>
    if s.isGamma then signed x fun x => pow x t.g
    else signed x fun x => if x ≤ t.d then mad t.c x t.f else pow (mad t.a x t.b) t.g + t.e

/-- The same function for red, green and blue, or none. -/
def Stage.each (s? : Option Stage) (p : Pixel) : Pixel := match s? with
  | none => p
  | some s => ⟨s.run p.r, s.run p.g, s.run p.b, p.a⟩

/-- `matrix_3x3` -/
def turned (m : Skcms.Matrix) (p : Pixel) : Pixel :=
  let row (r : Skcms.Row) : Float32 := mad p.r r.a (mad p.g r.b (p.b * r.c))
  ⟨row m.x, row m.y, row m.z, p.a⟩

/-- `ootf`: each color times a power of the brightness that three weights give. -/
def brightened (w : Skcms.Row) (p : Pixel) : Pixel :=
  let y := w.a * p.r + w.b * p.g + w.c * p.b
  let y := signed y fun y => pow y w.more
  ⟨p.r * y, p.g * y, p.b * y, p.a⟩

/-- `unpremul` and `premul` -/
def divided (p : Pixel) : Pixel := let over := 1 / p.a; let over := if over < .ofBits 0x7f800000 then over else 0; ⟨p.r * over, p.g * over, p.b * over, p.a⟩
def multiplied (p : Pixel) : Pixel := ⟨p.r * p.a, p.g * p.a, p.b * p.a, p.a⟩

/-- `to_unorm` for 8 bits. A number that is none becomes the largest one. -/
def toByte (x : Float32) : UInt8 := let x := x * 255; if x ≤ 0 then 0 else if x < 255 then (round x).toUInt8 else 255

end Pipeline

/-- How the colors of some pixels stand beside their alpha. -/
inductive AlphaType where
  | opaque
  | straight
  | multiplied
deriving Repr, DecidableEq

/-- `SkColorSpaceXformSteps`: what is done, in this order. -/
structure Steps where
  isDivided : Bool := false
  linear? : Option Pipeline.Stage := none
  brightened? : Option Skcms.Row := none
  matrix? : Option Skcms.Matrix := none
  darkened? : Option Skcms.Row := none
  encoded? : Option Pipeline.Stage := none
  isMultiplied : Bool := false
deriving Inhabited

namespace Steps

/-- PQ and HLG with light between 0 and 1. -/
def pq : Skcms.Transfer := { g := -2, a := -107 / 128, b := 1, c := 32 / 2523, d := 2413 / 128, e := -2392 / 128, f := 8192 / 1305 }
def hlg : Skcms.Transfer := .ofHlg

/-- `set_ootf_Y`: what red, green and blue of a space add to the brightness, by the primaries of BT.2020, and the power beside them. -/
def weights (s : ColorSpace) (power : Float32) : Skcms.Row :=
  let m := ((ColorSpace.rec2020.inverse?.getD .one).times s.toXyz)
  let of (a b c : Float32) : Float32 := 0 + a * 0.262700 + b * 0.678000 + c * 0.059300
  { a := of m.x.a m.y.a m.z.a, b := of m.x.b m.y.b m.z.b, c := of m.x.c m.y.c m.z.c, more := power }

/-- The steps from one space to another (`SkColorSpaceXformSteps::SkColorSpaceXformSteps`). -/
def between (from_ to : ColorSpace) (alpha alphaThere : AlphaType) : Steps :=
  let alphaThere := if alphaThere = .opaque then alpha else alphaThere
  if from_ == to && alpha = alphaThere then {} else
    let (linear?, brightened?, scale) : Option Skcms.Transfer × Option Skcms.Row × Float32 := match from_.transfer.kind with
      | .pq => (some pq, none, 10000 / from_.transfer.a)
      | .hlg => (some hlg, if from_.transfer.c != 1 then some (weights from_ (from_.transfer.c - 1)) else none, from_.transfer.b / from_.transfer.a)
      | _ => (if from_.transfer == .linear then none else some from_.transfer, none, 1)
    let (encoded?, darkened?, scale) : Option Skcms.Transfer × Option Skcms.Row × Float32 := match to.transfer.kind with
      | .pq => (pq.invert?, none, scale / (10000 / to.transfer.a))
      | .hlg => (hlg.invert?, if to.transfer.c != 1 then some (weights to (1 / to.transfer.c - 1)) else none, scale / (to.transfer.b / to.transfer.a))
      | _ => (if to.transfer == .linear then none else some (to.transfer.invert?.getD .toSrgb), none, scale)
    let isTurned := !(from_.toXyz == to.toXyz) || scale != 1
    let matrix? := if isTurned then
        let m := (to.toXyz.inverse?.getD (Skcms.Matrix.srgb.inverse?.getD .one)).times from_.toXyz
        let row (r : Skcms.Row) : Skcms.Row := ⟨r.a * scale, r.b * scale, r.c * scale, 0⟩
        some ⟨row m.x, row m.y, row m.z⟩
      else none
    let (brightened?, darkened?) := match brightened?, darkened? with
      | some b, some d => if !isTurned && (b.more + 1) * (d.more + 1) == 1 then (none, none) else (some b, some d)
      | b, d => (b, d)
    let isSame := brightened?.isNone && !isTurned && darkened?.isNone && linear?.isSome && encoded?.isSome && from_.transfer == to.transfer
    let (linear?, encoded?) := if isSame then (none, none) else (linear?, encoded?)
    let isDivided : Bool := alpha = .multiplied
    let isMultiplied : Bool := alpha ≠ .opaque && alphaThere = .multiplied
    let isIdle := isDivided && isMultiplied && linear?.isNone && encoded?.isNone
    let stage (t : Skcms.Transfer) : Pipeline.Stage := { transfer := t }
    { isDivided := isDivided && !isIdle, linear? := linear?.map stage, brightened?, matrix?, darkened?, encoded? := encoded?.map stage, isMultiplied := isMultiplied && !isIdle }

/-- `SkColorSpaceXformSteps::apply` for a pipeline. -/
def run (s : Steps) (p : Pixel) : Pixel :=
  let light (w? : Option Skcms.Row) (p : Pixel) : Pixel := match w? with | none => p | some w => Pipeline.brightened w p
  let p := if s.isDivided then Pipeline.divided p else p
  let p := light s.brightened? (Pipeline.Stage.each s.linear? p)
  let p := match s.matrix? with | none => p | some m => Pipeline.turned m p
  let p := Pipeline.Stage.each s.encoded? (light s.darkened? p)
  if s.isMultiplied then Pipeline.multiplied p else p

end Steps

end Raster.Skia
