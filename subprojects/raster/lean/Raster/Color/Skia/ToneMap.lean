import Raster.Color.Skia.Steps
import Raster.Elementary
import Raster.Libm

/-!
# Bright lights on a screen that has none, as Skia shows them

A picture can have lights that are brighter than white: one in PQ or HLG, or one whose ICC profile says so in its tag `HAGC`, which has the metadata of SMPTE ST 2094-50. On a screen whose brightest light is white, Chromium 159.0.8154.112 makes the lights of such
a picture darker by a curve. This follows `src/codec/SkHdrAgtm.cpp` and `src/codec/SkHdrAgtmParse.cpp` in Skia's revision of it.

A curve has points, which are kept in binary16, and gives the exponent of a power of 2, the gain. It is asked for a mixture of red, green, blue, the largest and the smallest of them, for all three at once, or for each of them on its own. A picture in PQ or HLG without a
curve gets one from the luminances of its white and of its brightest light.

The metadata can have curves for several screens. The darkest screen has white as its brightest light, which is what every picture is shown on here, so only the first curve is ever asked, and only where the picture itself is for a brighter one.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkHdrAgtm.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkHdrAgtmParse.cpp>
-/

namespace Raster.Skia

open Raster.Skcms (Pixel)

/-- The number of binary16 that is nearest to one of binary32, the even one of two: `vcvtps2ph`. -/
def half (x : Float32) : Float32 :=
  if x.isNaN then x else
    let sign := x.toBits &&& 0x80000000
    let (least, most) : Float32 × Float32 := (.ofBits 0x38800000, 65520)
    let size := x.abs
    let bits := size.toBits
    let odd := (bits >>> 13) &&& 1
    let near := if size < least then ((size + 0.5) - 0.5).toBits else if most ≤ size then 0x7f800000 else (bits + 0xfff + odd) &&& 0xffffe000
    .ofBits (sign ||| near)

/-- A point of a curve of gains, with its slope. -/
structure GainPoint where
  x : Float32
  y : Float32
  slope : Float32 := 0
deriving Inhabited, BEq

/-- What a curve is asked for: how much each color counts for all three, the largest and the smallest of them, and each one for itself. -/
structure Mixture where
  red : Float32 := 0
  green : Float32 := 0
  blue : Float32 := 0
  largest : Float32 := 0
  smallest : Float32 := 0
  own : Float32 := 0
deriving Inhabited, BEq

/-- A curve, and for which screen it is: the brightest light beside white, as an exponent of 2. -/
structure GainCurve where
  headroom : Float32
  mixture : Mixture
  points : Array GainPoint
deriving Inhabited, BEq

/-- `HeadroomAdaptiveToneMap`: the brightest light of the picture itself, the primaries of the lights that the curves are for, as x and y, and the curves. -/
structure GainMap where
  headroom : Float32
  primaries : List Float32
  curves : Array GainCurve := #[]
deriving Inhabited, BEq

/-- `AdaptiveGlobalToneMap`: the luminance of white, and the curves, if there are any. -/
structure Gains where
  white : Float32 := 203
  map? : Option GainMap := none
  /-- Whether the curves are those for a brightest light, and not of the metadata. -/
  isMade : Bool := false
deriving Inhabited, BEq

namespace GainMap

def rec2020 : List Float32 := (ColorSpace.pointsOf? 9).getD []

/-- `PopulateUsingRwtmo`: the curve for a screen without bright lights, for a picture with this brightest one. -/
def ofHeadroom (headroom : Float32) : GainMap :=
  if headroom == 0 then { headroom, primaries := rec2020 } else
    let part := let p := headroom / Libm.log2f (1000 / 203); if 1 < p then 1 else p
    let knee : Float32 := 1 - 0.5 * part
    let kappa : Float32 := 0.65
    let most := Libm.exp2f headroom
    let midX := (1 - kappa) * 1 + kappa * (1 * 1 / knee)
    let midY := (1 - kappa) * knee + kappa * 1
    -- A parabola from white to the brightest light, which becomes white.
    let (ax, ay) := (1 - 2 * midX + most, knee - 2 * midY + 1)
    let (bx, by_) := (2 * midX - 2 * 1, 2 * midY - 2 * knee)
    let points := (Array.range 8).map fun (i : Nat) =>
      let t := i.toFloat32 / 7
      let x := 1 + t * (bx + t * ax)
      let y := knee + t * (by_ + t * ay)
      let m := (2 * ay * t + by_) / (2 * ax * t + bx)
      (⟨x, Libm.log2f (y / x), (x * m - y) / (0.6931472 * x * y)⟩ : GainPoint)
    { headroom, primaries := rec2020, curves := #[{ headroom := 0, mixture := { largest := 1 }, points }] }

/-- Whether a number is negative, −0 too: `signbit`. -/
def isNegative (x : Float32) : Bool := 0x80000000 ≤ x.toBits

/-- `PopulateSlopeFromPCHIP`: slopes by which a curve has no peaks between its points. -/
def sloped (points : Array GainPoint) : Array GainPoint :=
  let n := points.size
  let x (i : Nat) : Float32 := (points[i]?.getD default).x
  let y (i : Nat) : Float32 := (points[i]?.getD default).y
  let h := (Array.range (n - 1)).map fun i => x (i + 1) - x i
  let s := (Array.range (n - 1)).map fun i => let w := x (i + 1) - x i; if w != 0 then (y (i + 1) - y i) / w else 0
  let width (i : Nat) : Float32 := h[i]?.getD 0
  let slope (i : Nat) : Float32 := s[i]?.getD 0
  let isBefore (i : Nat) : Bool := i + 1 < n && x i < x (i + 1)
  let atEnd (h0 h1 s0 s1 : Float32) : Float32 :=
    let m := ((2 * h0 + h1) * s0 - h0 * s1) / (h0 + h1)
    if isNegative m != isNegative s0 then 0 else if isNegative m != isNegative s1 && 3 * s0.abs < m.abs then 3 * s0 else m
  let steep (i : Nat) : Float32 :=
    let isBehind : Bool := 0 < i && isBefore (i - 1)
    if isBehind && isBefore i then
      let (h0, h1, s0, s1) := (width (i - 1), width i, slope (i - 1), slope i)
      if isNegative s0 != isNegative s1 || s0 == 0 && s1 == 0 then 0 else 3 * (h0 + h1) * s0 * s1 / ((2 * h0 + h1) * s0 + (h0 + 2 * h1) * s1)
    else if isBefore i then if isBefore (i + 1) then atEnd (width i) (width (i + 1)) (slope i) (slope (i + 1)) else slope i
    else if isBehind then if 1 < i && isBefore (i - 2) then atEnd (width (i - 1)) (width (i - 2)) (slope (i - 1)) (slope (i - 2)) else slope (i - 1)
    else 0
  points.mapIdx fun i p => { p with slope := steep i }

end GainMap

namespace Gains

/-- The next number of some bytes. -/
def next (data : ByteArray) (bytes : Nat) : StateT Nat Option Nat := fun i => if i + bytes ≤ data.size then some (bigEndian data i bytes, i + bytes) else none

def check (isSo : Bool) : StateT Nat Option Unit := fun i => if isSo then some ((), i) else none

/-- A number that stands for a part of `scale`, between two bounds: `uint16_to_float`. -/
def part (least most offset : Nat) (scale : Float32) (v : Nat) : Float32 := Float32.ofInt ((min most (max least v) : Nat) - (offset : Int)) / scale

/-- What `parse_component_mixing` reads. -/
def mixture? (data : ByteArray) : StateT Nat Option Mixture := do
  let flags ← next data 1
  if flags / 64 ≠ 3 then check (flags % 64 = 0)
  match flags / 64 with
  | 0 => return { largest := 1 }
  | 1 => return { own := 1 }
  | 2 => return { red := 1 / 6, green := 1 / 6, blue := 1 / 6, largest := 1 / 2 }
  | _ =>
    let parts ← (List.range 6).mapM fun k => do if flags.testBit (5 - k) then return part 0 50000 0 50000 (← next data 2) else pure 0
    let sum := parts.foldl (· + ·) 0
    check (sum != 0)
    match parts.map (· / sum) with
    | [red, green, blue, largest, smallest, own] => return { red, green, blue, largest, smallest, own }
    | _ => return {}

/-- `AdaptiveGlobalToneMap::parse`, with what `Validate` asks for. -/
def read? (data : ByteArray) : Option Gains := do
  let own ← (show StateT Nat Option Gains from do
    -- A version of three bits, and the version that a reader needs at least.
    check ((← next data 1) % 32 = 0)
    let flags ← next data 1
    check (flags % 64 = 0)
    let white ← if flags.testBit 7 then (part 1 50000 0 5 ·) <$> next data 2 else pure 203
    if !flags.testBit 6 then return { white }
    let brightest ← next data 2
    let headroom := part 0 60000 0 10000 brightest
    let flags ← next data 1
    if flags.testBit 7 then
      check (flags % 128 = 0)
      return { white, map? := some (GainMap.ofHeadroom headroom), isMade := true }
    let primaries ← match flags / 4 % 4 with
      | 0 => pure ((ColorSpace.pointsOf? 1).getD [])
      | 1 => pure ((ColorSpace.pointsOf? 12).getD [])
      | 2 => pure GainMap.rec2020
      | _ => (List.range 8).mapM fun _ => do return part 0 50000 0 50000 (← next data 2)
    let (isOneMixture, isOneAxis) := (flags.testBit 1, flags.testBit 0)
    let mut curves : Array GainCurve := #[]
    let mut axis : Bool × List Float32 := (false, [])
    for _ in [0:min 4 (flags / 16 % 8)] do
      let other ← next data 2
      let mixture ← match curves[0]?, isOneMixture with
        | some first, true => pure first.mixture
        | _, _ => mixture? data
      if curves.isEmpty || !isOneAxis then
        let shape ← next data 1
        check (shape % 4 = 0)
        axis := (shape.testBit 2, ← (List.range (shape / 8 + 1)).mapM fun _ => do return part 0 64000 0 1000 (← next data 2))
      let sign : Float32 := if brightest < other then 1 else -1
      let values ← axis.2.mapM fun _ => do return sign * part 0 60000 0 10000 (← next data 2)
      let points := ((axis.2.zip values).map fun (x, y) => ({ x, y } : GainPoint)).toArray
      let points ← if axis.1 then pure (GainMap.sloped points) else points.mapM fun p => do
        let angle := widen (part 1 35999 18000 (36000 / 3.14159265) (← next data 2))
        return { p with slope := narrow (Elementary.sin angle / Elementary.cos angle) }
      curves := curves.push { headroom := part 0 60000 0 10000 other, mixture, points }
    return { white, map? := some { headroom, primaries, curves } }).run' 0
  if let some m := own.map?.filter fun _ => !own.isMade then
    guard (m.curves.all fun c => c.headroom != m.headroom && c.points.all fun p => p.slope.abs < .ofBits 0x7f800000)
    guard ((m.curves.zip (m.curves.extract 1 m.curves.size)).all fun (c, d) => c.headroom < d.headroom)
    guard (m.curves.all fun c => (c.points.zip (c.points.extract 1 c.points.size)).all fun (p, q) => p.x < q.x || p.x == q.x && p.y == q.y)
  return own

end Gains

/-- What is done with light on a screen whose brightest light is white: it is scaled so that white is 1, and gets a gain, as light by some primaries. -/
structure ToneMap where
  scale : Float32 := 1
  space : ColorSpace
  curve? : Option (Mixture × Array GainPoint) := none
deriving Inhabited, BEq

namespace ToneMap

/-- `NormalizeComponentMixing` -/
def evened (m : Mixture) : Mixture :=
  let sum := m.red + m.green + m.blue + m.largest + m.smallest + m.own
  if sum ≤ 0 then m else
    let over := 1 / sum
    ⟨m.red * over, m.green * over, m.blue * over, m.largest * over, m.smallest * over, m.own * over⟩

/-- `MakeColorFilter` for these curves. None where the primaries are none. -/
def of? (m : GainMap) (scale : Float32) : Option ToneMap := do
  let space ← ColorSpace.make? .linear (← ColorSpace.ofPoints? m.primaries)
  let curve? := (m.curves[0]?.filter fun c => c.headroom < m.headroom).map fun c => (evened c.mixture, c.points.map fun p => ⟨half p.x, half p.y, half p.slope⟩)
  return { scale, space, curve? }

/-- `EvalGainCurve`: the gain for a light. Before the first point it is the same everywhere, behind the last one the light stays the same. -/
def gainAt (points : Array GainPoint) (x : Float32) : Float32 :=
  let first := points[0]!
  let last := points[points.size - 1]!
  if x ≤ first.x then first.y
  else if last.x ≤ x then last.y + Pipeline.log2 (last.x / x)
  else between 5 0 (points.size - 1) first last
where
  /-- The points on both sides are looked for, and a cubic goes from one to the other. -/
  between : Nat → Nat → Nat → GainPoint → GainPoint → Float32
    | 0, _, _, a, b => cubic a b
    | n + 1, i, j, a, b =>
      if j ≤ i + 1 then cubic a b else
        let k := (i + j + 1) / 2
        let own := points[k]!
        if x == own.x then own.y else if x < own.x then between n i k a own else between n k j own b
  cubic (a b : GainPoint) : Float32 :=
    let h := b.x - a.x
    let (ma, mb) := (a.slope * h, b.slope * h)
    let c3 := 2 * a.y + ma - 2 * b.y + mb
    let c2 := -3 * a.y + 3 * b.y - 2 * ma - mb
    let t := (x - a.x) / h
    ((c3 * t + c2) * t + ma) * t + a.y

/-- The program `gAgtmSKSL`, for light that is multiplied by alpha. -/
def lit (m : ToneMap) (p : Pixel) : Pixel :=
  let p : Pixel := ⟨p.r * m.scale, p.g * m.scale, p.b * m.scale, p.a⟩
  match m.curve? with
  | none => p
  | some (mix, points) =>
    let over := if p.a == 0 then 1 else 1 / p.a
    let (r, g, b) := (p.r * over, p.g * over, p.b * over)
    let most := let m := if g < r then r else g; if b < m then m else b
    let least := let m := if r < g then r else g; if m < b then m else b
    let all := Pipeline.mad mix.red r (Pipeline.mad mix.green g (mix.blue * b)) + mix.largest * most + mix.smallest * least
    let gain (x : Float32) : Float32 := Pipeline.pow2 (gainAt points x)
    if mix.own == 0 then let own := gain all; ⟨p.r * own, p.g * own, p.b * own, p.a⟩
    else ⟨p.r * gain (mix.own * r + all), p.g * gain (mix.own * g + all), p.b * gain (mix.own * b + all), p.a⟩

/-- The way from sRGB, with lights above 1, to the space of the curve and back again (`SkWorkingFormatColorFilter`). -/
def there (m : ToneMap) : Steps := .between .srgb m.space .multiplied .multiplied
def back (m : ToneMap) : Steps := .between m.space .srgb .multiplied .multiplied

end ToneMap

end Raster.Skia
