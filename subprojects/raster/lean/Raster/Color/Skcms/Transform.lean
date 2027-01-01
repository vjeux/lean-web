import Raster.Color.Skcms.Profile

/-!
# From one profile to another, as skcms does it

`transform?` has the steps of `skcms_Transform` between what it loads and what it stores. What a step does is in `src/Transform_inl.h`, where eight or sixteen pixels go at once; each pixel gets the same there as it gets here alone.

What has its own rules:

* for PQ and HLG, by the numbers of H.273, the curves and the tables of a profile don't count;
* ink goes the other way round: 255 is none, as Photoshop writes it;
* a profile has to have formulas, tables that go back, or PQ or HLG, for colors to go to its device.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/modules/skcms/skcms.cc>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/modules/skcms/src/Transform_inl.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/modules/skcms/src/skcms_Transform.h>
-/

namespace Raster.Skcms

open Raster.Icc (Numbers)

/-- Four numbers of a pixel. Ink has its black where the others have their alpha. -/
structure Pixel where
  r : Float32
  g : Float32
  b : Float32
  a : Float32 := 1
deriving Inhabited

/-- Between 0 and 1, and 0 for what is no number. -/
@[inline] def clamp (x : Float32) : Float32 := let x := if 1 < x then 1 else x; if 0 < x then x else 0

def Pixel.clamp (p : Pixel) : Pixel := ⟨Skcms.clamp p.r, Skcms.clamp p.g, Skcms.clamp p.b, Skcms.clamp p.a⟩

/-! ## Curves -/

/-- A function of numbers that aren't negative, for all: the sign comes back. What is no number, as the difference of two infinite ones, is negative: processors of x86 set its sign, and Lean shows all of these as one. -/
@[inline] def signed (x : Float32) (f : Float32 → Float32) : Float32 :=
  let bits := if x.isNaN then 0xffc00000 else x.toBits
  let sign := bits &&& 0x80000000
  .ofBits (sign ||| (f (.ofBits (bits ^^^ sign))).toBits)

/-- `apply_gamma`, `apply_tf`, `apply_pq`, `apply_hlg` and `apply_hlginv`; none for the function that changes nothing and for one that is none (`select_curve_op`). -/
def Transfer.applied? (t : Transfer) : Option (Float32 → Float32) :=
  if t.isGamma then if t.g == 1 then none else some fun x => signed x fun x => pow x t.g
  else match t.kind with
    | .invalid | .pq | .hlg => none
    | .srgbish => some fun x => signed x fun x => if x < t.d then t.c * x + t.f else pow (t.a * x + t.b) t.g + t.e
    | .pqish => some fun x => signed x fun x =>
      let over := t.a + t.b * pow x t.c
      pow ((if over < 0 then 0 else over) / (t.d + t.e * pow x t.c)) t.f
    | .hlgish =>
      let k := t.f + 1
      some fun x => k * signed x fun x => if x * t.a ≤ 1 then pow (x * t.a) t.b else exp ((x - t.e) * t.c) + t.d
    | .hlgInverse =>
      let k := t.f + 1
      some fun x => signed x fun x => let x := x / k; if x ≤ 1 then t.a * pow x t.b else t.c * log (x - t.d) + t.e

/-- The numbers of a table, each as a part of the largest one. -/
def parts (values : Numbers) (k : Nat) : Float32 :=
  if values.width = 1 then (values.data[values.start + k]?.getD 0).toFloat32 * (1 / 255)
  else ((values.data[values.start + 2 * k]?.getD 0).toUInt16 * 256 + (values.data[values.start + 2 * k + 1]?.getD 0).toUInt16).toFloat32 * (1 / 65535)

/-- `minus_1_ulp` -/
@[inline] def minusOneUlp (x : Float32) : Float32 := .ofBits (x.toBits - 1)

/-- `table`: between two neighbors. -/
def tableAt (values : Numbers) (x : Float32) : Float32 :=
  let place := clamp x * (values.count - 1).toFloat32
  let low := place.toUInt32
  let high := (minusOneUlp (place + 1)).toUInt32
  let l := parts values low.toNat
  l + (parts values high.toNat - l) * (place - low.toFloat32)

def Curve.applied? : Curve → Option (Float32 → Float32)
  | .function own => own.applied?
  | .table values => some (tableAt values)

@[inline] def larger (x y : Float32) : Float32 := if y < x then x else y
@[inline] def smaller (x y : Float32) : Float32 := if x < y then x else y

/-- `eval_curve` -/
def Curve.value (c : Curve) (x : Float32) : Float32 := match c with
  | .function own => own.eval x
  | .table values => tableAt values x

def Curve.count : Curve → Nat
  | .function _ => 0
  | .table values => values.count

/-- `skcms_MaxRoundtripError`: how far from its place a number comes back, at most. -/
def Curve.farthest (c : Curve) (back : Transfer) : Float32 :=
  let count := max 256 c.count
  let step : Float32 := 1 / (count - 1).toFloat32
  count.fold (init := 0) fun i _ far => let x := i.toFloat32 * step; larger far (x - back.eval (c.value x)).abs

/-- `skcms_AreApproximateInverses` -/
def Curve.isUndoneBy (c : Curve) (back : Transfer) : Bool := c.farthest back < 1 / 512

/-- The curves of up to four channels as functions; none where nothing changes. -/
structure Curves where
  r : Option (Float32 → Float32)
  g : Option (Float32 → Float32)
  b : Option (Float32 → Float32)
  a : Option (Float32 → Float32)

def Curves.of (all : List Curve) : Curves :=
  let of (k : Nat) : Option (Float32 → Float32) := all[k]?.bind Curve.applied?
  ⟨of 0, of 1, of 2, of 3⟩

def Curves.run (c : Curves) (p : Pixel) : Pixel :=
  let by_ (f? : Option (Float32 → Float32)) (x : Float32) : Float32 := match f? with | none => x | some f => f x
  ⟨by_ c.r p.r, by_ c.g p.g, by_ c.b p.b, by_ c.a p.a⟩

/-! ## Tables and matrices -/

/-- `clut`: the sum over all corners of a cell, each by the product of its parts on the axes, in the order of the first axis. -/
def looked (grid : List Nat) (outputs : Nat) (values : Numbers) (p : Pixel) : Pixel :=
  -- For each axis the places of both neighbors, times what one step is, and their parts.
  let axes := (grid.zip [p.r, p.g, p.b, p.a]).foldr (init := (([] : List (Nat × Nat × Float32 × Float32)), 1)) fun (count, x) (all, stride) =>
    let place := clamp x * (count - 1).toFloat32
    let low := place.toUInt32
    let high := (minusOneUlp (place + 1)).toUInt32
    let t := place - low.toFloat32
    ((low.toNat * stride, high.toNat * stride, 1 - t, t) :: all, stride * count)
  -- The first axis comes first in a product, and then from the last one back to the second.
  let order := match axes.1 with | [] => [] | first :: rest => first :: rest.reverse
  let bits := match order with | [] => [] | _ :: rest => 0 :: (List.range rest.length).map fun k => rest.length - k
  let corners := (List.range (2 ^ grid.length)).map fun corner =>
    (order.zip bits).foldl (init := ((0 : Nat), (1 : Float32), true)) fun (i, w, isFirst) ((low, high, s, t), bit) =>
      let isHigh := corner / 2 ^ bit % 2 = 1
      let weight := if isHigh then t else s
      (i + (if isHigh then high else low), if isFirst then weight else w * weight, false)
  let sum (k : Nat) : Float32 := corners.foldl (init := 0) fun sum (i, w, _) => sum + w * parts values (outputs * i + k)
  ⟨sum 0, sum 1, sum 2, if outputs = 4 then sum 3 else p.a⟩

/-- `matrix_3x3` -/
def Matrix.turned (m : Matrix) (p : Pixel) : Pixel := let (r, g, b) := m.applied (p.r, p.g, p.b); ⟨r, g, b, p.a⟩

/-- `matrix_3x4`. Such a matrix that changes nothing is left out, which one of three columns isn't. -/
def Matrix.moved? (m : Matrix) : Option Matrix := if m == .one then none else some m
def Matrix.moved (m? : Option Matrix) (p : Pixel) : Pixel := match m? with
  | none => p
  | some m => let row (r : Row) : Float32 := r.a * p.r + r.b * p.g + r.c * p.b + r.more; ⟨row m.x, row m.y, row m.z, p.a⟩

/-- `lab_to_xyz` -/
def labToXyz (p : Pixel) : Pixel :=
  let l := p.r * 100
  let a := p.g * 255 - 128
  let b := p.b * 255 - 128
  let y := (l + 16) * (1 / 116)
  let x := y + a * (1 / 500)
  let z := y - b * (1 / 200)
  let cubed (v : Float32) : Float32 := if 0.008856 < v * v * v then v * v * v else (v - 16 / 116) * (1 / 7.787)
  ⟨cubed x * 0.9642, cubed y, cubed z * 0.8249, p.a⟩

/-- `xyz_to_lab` -/
def xyzToLab (p : Pixel) : Pixel :=
  let root (v : Float32) : Float32 := if 0.008856 < v then pow v (1 / 3) else v * 7.787 + 16 / 116
  let (x, y, z) := (root (p.r * (1 / 0.9642)), root p.g, root (p.b * (1 / 0.8249)))
  ⟨(y * 116 - 16) * (1 / 100), ((x - y) * 500 + 128) * (1 / 255), ((y - z) * 200 + 128) * (1 / 255), p.a⟩

/-- `compute_Y_in_xyzd50` -/
def brightness (p : Pixel) : Float32 := -0.02831655 * p.r + 1.00995452 * p.g + 0.02102382 * p.b

/-- `hlg_ootf_scale`: what a screen of 1,000 cd/m² makes of HLG's light, in parts of 203; and back, `hlginv_ootf_scale`. -/
def brightened (p : Pixel) : Pixel :=
  let y := signed (brightness p) fun y => pow y 0.2
  ⟨p.r * y * (1000 / 203), p.g * y * (1000 / 203), p.b * y * (1000 / 203), p.a⟩
def darkened (p : Pixel) : Pixel :=
  let p : Pixel := ⟨p.r * (203 / 1000), p.g * (203 / 1000), p.b * (203 / 1000), p.a⟩
  let y := signed (brightness p) fun y => pow y (1 / 1.2 - 1)
  ⟨p.r * y, p.g * y, p.b * y, p.a⟩

/-! ## A whole transform -/

def isInk (p : Profile) : Bool := p.space = Icc.code "CMYK"

/-- Which curves the numbers of H.273 stand for; the others don't count here. -/
def Profile.bright? (p : Profile) : Option Kind := do
  let (_, transfer, _) ← p.codePoints?
  guard p.toXyz?.isSome
  if transfer = 16 then some .pqish else if transfer = 18 then some .hlgish else none

/-- Where the colors of a transform go: into tables, or through a matrix and three functions, which for HLG come behind what a screen makes of it. -/
inductive Target where
  | tables (own : Tables) (isLab : Bool)
  | functions (fromXyz : Matrix) (all : List Curve) (isHlg : Bool)

/-- `prep_for_destination` -/
def Profile.target? (p : Profile) : Option Target := do
  let fromXyz? := p.toXyz?.bind Matrix.inverse?
  let three (own : Transfer) : List Curve := List.replicate 3 (.function (own.invert?.getD default))
  match p.bright?, fromXyz? with
  | some .pqish, some m => return .functions m (three .ofPq) false
  | some _, some m => return .functions m (three .ofHlg) true
  | _, _ =>
    if let some own := p.backward? then return .tables own p.isLab
    let (r, g, b) ← p.curves?
    let back? : Curve → Option Curve | .function own => own.invert?.map .function | .table _ => none
    return .functions (← fromXyz?) [← back? r, ← back? g, ← back? b] false

/-- The steps from the numbers of one device to those of another (`skcms_Transform`), but for ink, which is turned around by `inked`; none where there is no way. -/
def transform? (from_ to : Profile) : Option (Pixel → Pixel) := do
  let target ← to.target?
  -- The light of the first device, whether it is X, Y and Z already, and whether it is HLG's.
  let ofCurves (all : List Curve) : Pixel → Pixel := (Curves.of all).run
  let (light, isXyz, isHlg) ← match from_.bright?, from_.forward?, from_.curves?, from_.toXyz? with
    | some .pqish, _, _, _ => some (ofCurves (List.replicate 3 (.function .ofPq)), false, false)
    | some _, _, _, _ => some (ofCurves (List.replicate 3 (.function .ofHlg)), false, true)
    | none, some own, _, _ =>
      let first := Curves.of own.device
      let middle := Curves.of own.middle
      let matrix? := own.matrix.moved?
      let last := Curves.of own.connected
      let isLab := from_.isLab
      some (fun (p : Pixel) =>
        let p := if own.grid.isEmpty then p else
          let p := looked own.grid 3 own.values (first.run p).clamp
          if own.grid.length = 4 then { p with a := 1 } else p
        let p := if own.middle.isEmpty then p else Matrix.moved matrix? (middle.run p)
        let p := last.run p
        if isLab then labToXyz p else p, true, false)
    | none, none, some (r, g, b), some _ => some (ofCurves [r, g, b], false, false)
    | _, _, _, _ => none
  let toXyz := (from_.toXyz?.getD .one).turned
  match target with
  | .tables own isLab =>
    let first := Curves.of own.connected
    let matrix? := own.matrix.moved?
    let middle := Curves.of own.middle
    let last := Curves.of own.device
    return fun p =>
      let p := light p
      let p := if isXyz then p else toXyz p
      let p := if isHlg then brightened p else p
      let p := first.run (if isLab then xyzToLab p else p)
      let p := if own.middle.isEmpty then p else middle.run (Matrix.moved matrix? p)
      if own.grid.isEmpty then p else last.run (looked own.grid own.device.length own.values p.clamp)
  | .functions fromXyz all isHlgToo =>
    let last := ofCurves all
    let back := fromXyz.turned
    if isHlg ≠ isHlgToo then
      return fun p =>
        let p := light p
        let p := if isXyz then p else toXyz p
        let p := if isHlg then brightened p else p
        last (back (if isHlgToo then darkened p else p))
    else if isXyz then return fun p => last (back (light p))
    else if from_.toXyz? == to.toXyz? then return fun p => last (light p)
    else
      let whole := (fromXyz.times (from_.toXyz?.getD .one)).turned
      return fun p => last (whole (light p))

/-- `invert`, for a device with ink. -/
def inked (isOne : Bool) : Pixel → Pixel := if isOne then fun p => ⟨1 - p.r, 1 - p.g, 1 - p.b, 1 - p.a⟩ else id

/-! ## Pixels of bytes -/

/-- How colors stand beside their alpha: nothing is looked at, each was multiplied by it, or all are opaque. -/
inductive Alpha where
  | straight
  | multiplied
  | opaque
deriving Repr, DecidableEq

@[inline] def ofByte (x : UInt8) : Float32 := x.toFloat32 * (1 / 255)

/-- `to_fixed` of 255 times a number between 0 and 1. -/
@[inline] def toByte (x : Float32) : UInt8 := (x * 255 + 0.5).toUInt8

/-- `skcms_Transform` for four bytes of each pixel, red first. Ink has no alpha, whatever is said of it. -/
def bytes? (from_ to : Profile) (alpha alphaThere : Alpha) : Option (Pixel → Pixel) := do
  let steps ← transform? from_ to
  let (alpha, alphaThere) := (if isInk from_ then .straight else alpha, if isInk to then .straight else alphaThere)
  let (first, last) := (inked (isInk from_), inked (isInk to))
  return fun p =>
    let p := first p
    let p := match alpha with
      | .straight => p
      | .opaque => { p with a := 1 }
      | .multiplied => let scale := 1 / p.a; let scale := if scale < .ofBits 0x7f800000 then scale else 0; ⟨p.r * scale, p.g * scale, p.b * scale, p.a⟩
    let p := last (steps p).clamp
    match alphaThere with
    | .straight => p
    | .opaque => { p with a := 1 }
    | .multiplied => ⟨p.r * p.a, p.g * p.a, p.b * p.a, p.a⟩

end Raster.Skcms
