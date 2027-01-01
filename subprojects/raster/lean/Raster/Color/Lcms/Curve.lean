import Raster.Conversion
import Raster.LibmWide
import Raster.Real.Elementary
import Raster.Real.Format

/-!
# The curves of Little CMS

WebKit on Linux has the colors of pictures changed by the Little CMS of the system. This is version 2.16 (`cmsgamma.c`, and the words of `cmsintrp.c` and `lcms2_internal.h`), as it runs on a processor with FMA: in the library of the system that Playwright's WebKit is tested on, each
product that is added to something is not rounded by itself, but for those of `EvaluateMatrix`.

A curve has a table of 16-bit numbers, and can have formulas besides; with binary32 numbers the formulas count where there are any, and with 16-bit numbers the table.

Converted from Little CMS 2.16, from these files:

* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsgamma.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsintrp.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/lcms2_internal.h>
-/

namespace Raster.Lcms

/-- `_cmsQuickSaturateWord` behind its first step: a 16-bit number of one that 0.5 has been added to already. What is less than 2⁻¹⁷ below an integer counts as that integer. -/
def saturated (x : Float) : UInt16 :=
  if x ≤ 0 then 0 else if 65535 ≤ x then 0xffff
  else
    let bits := (x - 32767 + 103079215104).toBits
    (bits >>> 16).toUInt16 + 32767

/-- A 16-bit number for one from 0 to 1. -/
def word (x : Float) : UInt16 := saturated (x.fma 65535 0.5)

/-- `_cmsQuantizeVal`: the i-th of so many places between 0 and 65,535. -/
def placed (i count : Nat) : UInt16 := saturated (i.toFloat * 65535 / (count - 1).toFloat + 0.5)

/-- `FROM_8_TO_16` and `FROM_16_TO_8` -/
@[inline] def ofByte (x : UInt8) : UInt16 := x.toUInt16 * 257
@[inline] def toByte (x : UInt16) : UInt8 := ((x.toUInt32 * 65281 + 8388608) >>> 24).toUInt8

/-- `From16ToFloat` -/
@[inline] def ofWord (x : UInt16) : Float32 := x.toFloat32 / 65535

/-- `fclamp` -/
def clamp (x : Float32) : Float32 := if x < 1.0e-9 || x.isNaN then 0 else if 1 < x then 1 else x

/-- `LinearInterp`: between two words, by a part in 65,536ths. -/
@[inline] def between (part : Nat) (low high : UInt16) : UInt16 :=
  let over : UInt32 := (high.toUInt32 - low.toUInt32) * part.toUInt32 + 0x8000
  (over >>> 16).toUInt16 + low

/-- `_cmsToFixedDomain` of a word on an axis with steps: where it is, and how far on to the next place. -/
@[inline] def placeOf (steps : Nat) (x : UInt16) : Nat × Nat :=
  let n := steps * x.toNat
  let n := n + (n + 0x7fff) / 0xffff
  (n / 65536, n % 65536)

/-- `cmsCurveSegment`: from one number to another a formula with its numbers, or points at equal distances, which is type 0. Types below 0 are formulas backwards. -/
structure Segment where
  low : Float32
  high : Float32
  type : Int
  numbers : Array Float := #[]
  points : Array Float32 := #[]
deriving Inhabited

structure Curve where
  segments : Array Segment := #[]
  table : Array UInt16
deriving Inhabited

/-- `MINUS_INF` and `PLUS_INF` -/
def farthest : Float32 := 1e22

/-- `MATRIX_DET_TOLERANCE` -/
def tolerance : Float := 0.0001

/-- The logarithm to the base 10 in binary64, the nearest one. -/
def log10 (x : Float) : Float :=
  match Real.binary64.ofBits x.toBits.toNat with
  | none => x
  | some x => match do return (← (Real.ofRat 90 x.toRat).ln 90).div 80 (← (Real.ofRat 90 10).ln 90) with
    | some i => .ofBits (Real.binary64.bitsOf (Real.binary64.nearest i.low)).toUInt64
    | none => 0

/-- `DefaultEvalParametricFn`, for the types that a profile can have and the way back that sRGB needs. -/
def formula (type : Int) (numbers : Array Float) (x : Float) : Float :=
  let n (i : Nat) : Float := numbers.getD i 0
  let none_ (i : Nat) : Bool := (n i).abs < tolerance
  let pow := Libm.powWide
  match type with
  | 1 => if x < 0 then (if (n 0 - 1).abs < tolerance then x else 0) else pow x (n 0)
  | 2 =>
    if none_ 1 then 0 else if -(n 2) / n 1 ≤ x then
      let e := (n 1).fma x (n 2)
      if 0 < e then pow e (n 0) else 0
    else 0
  | 3 =>
    if none_ 1 then 0 else
      let start := -(n 2) / n 1
      if (if start < 0 then 0 else start) ≤ x then
        let e := (n 1).fma x (n 2)
        if 0 < e then pow e (n 0) + n 3 else 0
      else n 3
  | 4 =>
    if n 4 ≤ x then
      let e := (n 1).fma x (n 2)
      if 0 < e then pow e (n 0) else 0
    else x * n 3
  | -4 =>
    let e := (n 1).fma (n 4) (n 2)
    if (if e < 0 then 0 else pow e (n 0)) ≤ x then if none_ 0 || none_ 1 then 0 else (pow x (1 / n 0) - n 2) / n 1
    else if none_ 3 then 0 else x / n 3
  | 5 =>
    if n 4 ≤ x then
      let e := (n 1).fma x (n 2)
      if 0 < e then pow e (n 0) + n 5 else n 5
    else x.fma (n 3) (n 6)
  | 6 =>
    let e := (n 1).fma x (n 2)
    if n 0 == 1 then e + n 3 else if e < 0 then n 3 else pow e (n 0) + n 3
  | 7 =>
    let e := (n 2).fma (pow x (n 0)) (n 3)
    if e ≤ 0 then n 4 else (n 1).fma (log10 e) (n 4)
  | 8 => (n 0).fma (pow (n 1) ((n 2).fma x (n 3))) (n 4)
  | _ => 0

/-- `LinLerp1Dfloat` -/
def alongPoints (points : Array Float32) (x : Float32) : Float32 :=
  let x := clamp x
  let steps := points.size - 1
  if x == 1 || steps = 0 then points.getD steps 0
  else
    let x := x * steps.toFloat32
    let (low, high) := (x.floor, x.ceil)
    let a := points.getD low.toUInt32.toNat 0
    (x - low).fma (points.getD high.toUInt32.toNat 0 - a) a

/-- `EvalSegmentedFn`. `isinf` is true for both signs, so a curve that goes to −∞ goes up, too. -/
def evalSegments (segments : Array Segment) (x : Float) : Float :=
  match segments.findRev? fun s => widen s.low < x && x ≤ widen s.high with
  | none => widen (-farthest)
  | some s =>
    let y := if s.type = 0 then widen (alongPoints s.points (narrow (x - widen s.low) / (s.high - s.low))) else formula s.type s.numbers x
    if y.isInf then widen farthest else y

namespace Curve

/-- `LinLerp1D` -/
def evalWord (c : Curve) (x : UInt16) : UInt16 :=
  let steps := c.table.size - 1
  if x = 0xffff || steps = 0 then c.table.getD steps 0
  else
    let (i, part) := placeOf steps x
    between part (c.table.getD i 0) (c.table.getD (i + 1) 0)

/-- `cmsEvalToneCurveFloat` -/
def eval (c : Curve) (x : Float32) : Float32 :=
  if c.segments.isEmpty then narrow ((c.evalWord (word (widen x))).toNat.toFloat / 65535)
  else narrow (evalSegments c.segments (widen x))

/-- `cmsBuildSegmentedToneCurve` -/
def ofSegments (segments : Array Segment) : Curve :=
  let count := match segments[0]? with
    | some s => if segments.size = 1 && s.type = 1 && (s.numbers.getD 0 0 - 1).abs < 0.001 then 2 else 4096
    | none => 4096
  ⟨segments, (Array.range count).map fun i => word (evalSegments segments (i.toFloat / (count - 1).toFloat))⟩

/-- `cmsBuildParametricToneCurve` -/
def ofFormula (type : Int) (numbers : Array Float) : Curve := ofSegments #[{ low := -farthest, high := farthest, type, numbers }]

/-- `cmsBuildTabulatedToneCurve16`, of a function of the place. -/
def sampled (count : Nat) (f : Nat → UInt16) : Curve := ⟨#[], (Array.range count).map f⟩

/-- `cmsIsToneCurveDescending` -/
def isFalling (c : Curve) : Bool := c.table.getD (c.table.size - 1) 0 < c.table.getD 0 0

/-- `cmsIsToneCurveLinear` -/
def isLine (c : Curve) : Bool := c.table.size.all fun i _ => ((c.table.getD i 0).toNat - (placed i c.table.size).toNat : Int).natAbs ≤ 15

/-- `cmsIsToneCurveMonotonic`, which lets a word go back by 2. -/
def isMonotonic (c : Curve) : Bool := (c.table.size - 1).all fun i _ =>
  let (a, b) := ((c.table.getD i 0).toNat, (c.table.getD (i + 1) 0).toNat)
  if c.isFalling then b ≤ a + 2 else a ≤ b + 2

/-- `IsDegenerated`: whether a twentieth of the words are 0, or 65,535. -/
def isFlat (c : Curve) : Bool :=
  let (zeros, ones) := (c.table.count 0, c.table.count 0xffff)
  !(zeros = 1 && ones = 1) && (c.table.size / 20 < zeros || c.table.size / 20 < ones)

/-- `cmsReverseToneCurveEx`, for a curve that is a table. A number that the table doesn't reach is put on the line of the one before. -/
def turned (c : Curve) (count : Nat) : Curve :=
  let at_ (i : Nat) : Float := (c.table.getD i 0).toNat.toFloat
  let steps := c.table.size - 1
  let isRising := c.table.getD 0 0 < c.table.getD steps 0
  let has (y : Float) (i : Nat) : Bool := let (a, b) := (at_ i, at_ (i + 1)); if a ≤ b then a ≤ y && y ≤ b else b ≤ y && y ≤ a
  let find (y : Float) : Option Nat := search (fun k => has y (if isRising then steps - 1 - k else k)) steps 0 |>.map fun k => if isRising then steps - 1 - k else k
  let out := count.fold (init := ((#[] : Array UInt16), (0 : Float), (0 : Float))) fun i _ (out, a, b) =>
    let y := i.toFloat * 65535 / (count - 1).toFloat
    match find y with
    | none => (out.push (saturated (a.fma y b + 0.5)), a, b)
    | some j =>
      let (y1, y2) := (j.toFloat * 65535 / steps.toFloat, (j + 1).toFloat * 65535 / steps.toFloat)
      if at_ j == at_ (j + 1) then (out.push (saturated ((if c.isFalling then y1 else y2) + 0.5)), a, b)
      else
        let a := (y2 - y1) / (at_ (j + 1) - at_ j)
        let b := (-(at_ (j + 1))).fma a y2
        (out.push (saturated (a.fma y b + 0.5)), a, b)
  ⟨#[], out.1⟩
where
  search (has : Nat → Bool) : (fuel k : Nat) → Option Nat
    | 0, _ => none
    | fuel + 1, k => if has k then some k else search has fuel (k + 1)

/-- `SlopeLimiting`: straight lines for the first 2 percent of a curve and for the last. -/
def limited (c : Curve) : Curve :=
  let count := c.table.size
  let first := (count.toFloat.fma 0.02 0.5).floor.toUInt32.toNat
  let last := count - first - 1
  let (low, high) : Float × Float := if c.isFalling then (65535, 0) else (0, 65535)
  let at_ (i : Nat) : Float := (c.table.getD i 0).toNat.toFloat
  let line (i : Nat) (slope : Float) : Nat → UInt16 := let start := (-slope).fma i.toFloat (at_ i); fun k => saturated (k.toFloat.fma slope start + 0.5)
  let (start, stop) := (line first ((at_ first - low) / first.toFloat), line last ((high - at_ last) / first.toFloat))
  ⟨c.segments, c.table.mapIdx fun i x => if i < first then start i else if last ≤ i then stop i else x⟩

end Curve

end Raster.Lcms
