import JpegXl.Filter
import Raster.CodePoints

/-!
# Colors (ISO/IEC 18181-1, annexes E and L)
-/

namespace JpegXl

open Raster (Chromaticity Primaries Matrix3)

/-- The numbers of a color. -/
abbrev Triple := Float × Float × Float

/-- The number of IEEE 754 for a ratio, by 64 bits of it. -/
def real (r : Rat) : Float := Raster.Elementary.nearest (r * 2 ^ 80).floor (-80)
def reals (v : Rat × Rat × Rat) : Triple := (real v.1, real v.2.1, real v.2.2)

@[inline] def dot (a b : Triple) : Float := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The white and the three primaries of a coding (Tables E.4 and E.5). -/
def Colors.places (own : Colors) : Primaries :=
  let point (p : Point) : Chromaticity := ⟨(p.x : Rat) / 1000000, (p.y : Rat) / 1000000⟩
  let white : Chromaticity := match own.white with
    | 2 => point own.whitePoint
    | 10 => ⟨1 / 3, 1 / 3⟩
    | 11 => ⟨314 / 1000, 351 / 1000⟩
    | _ => ⟨3127 / 10000, 3290 / 10000⟩
  match own.primaries with
  | 2 => { white, red := point own.red, green := point own.green, blue := point own.blue }
  | 9 => { white, red := ⟨708 / 1000, 292 / 1000⟩, green := ⟨170 / 1000, 797 / 1000⟩, blue := ⟨131 / 1000, 46 / 1000⟩ }
  | 11 => { white, red := ⟨680 / 1000, 320 / 1000⟩, green := ⟨265 / 1000, 690 / 1000⟩, blue := ⟨150 / 1000, 60 / 1000⟩ }
  | _ => {
      white, red := ⟨639998686 / 1000000000, 330010138 / 1000000000⟩, green := ⟨300003784 / 1000000000, 600003357 / 1000000000⟩
      blue := ⟨150002046 / 1000000000, 59997204 / 1000000000⟩ }

/-! ## From XYB to light (L.2) -/

/-- L.2.2: light with the primaries of sRGB, where 1 is as bright as the image says. -/
@[inline] def Opsin.light (own : Opsin) (roots : Triple) (scale : Float) (x y b : Float) : Triple :=
  let cube (v root bias : Float) : Float := let v := v - root; (v * v * v + bias) * scale
  let m (i : Nat) : Float := own.matrix.getD i 0
  let (l, n, s) := (cube (y + x) roots.1 (own.bias.getD 0 0), cube (y - x) roots.2.1 (own.bias.getD 1 0), cube b roots.2.2 (own.bias.getD 2 0))
  (m 0 * l + m 1 * n + m 2 * s, m 3 * l + m 4 * n + m 5 * s, m 6 * l + m 7 * n + m 8 * s)

/-! ## From light to the numbers of a coding (Table E.6) -/

/-- A power of a light that can be negative, for a color that the primaries don't reach. -/
@[inline] def signedPow (v e : Float) : Float := if v < 0 then -(Real.pow (-v) e) else Real.pow v e

/-- What makes numbers of a coding out of light with the primaries of sRGB. It is computed once for all samples. -/
structure Shade where
  coding : Colors
  /-- Of a light with the primaries of the coding, or of its luma where that is all there is. -/
  rows : Triple × Triple × Triple
  weights : Triple
  /-- What a light is multiplied by first, and the power that it is taken to: for PQ, 1 is as many cd/m² as the image says, and for a cinema's screen white has 48 cd/m² and the number 1 is 52.37 (SMPTE
  ST 428-1, as ITU-T H.273 has it). -/
  factor : Float
  power : Float
  /-- For HLG, which says what a scene had: the power of a whole light that undoes what a display makes of it (E.2). -/
  whole : Float

/-! The numbers of Table E.6. -/

def line709 : Float := 0.018
def slope709 : Float := 4.5
def factor709 : Float := 1.099
def less709 : Float := 0.099
def lineSrgb : Float := 0.0031308
def slopeSrgb : Float := 12.92
def factorSrgb : Float := 1.055
def lessSrgb : Float := 0.055
def pq1 : Float := 3424 / 4096
def pq2 : Float := 2413 / 128
def pq3 : Float := 2392 / 128
def pq4 : Float := 2523 / 32
def lineHlg : Float := 1 / 12
def hlgA : Float := 0.17883277
def hlgB : Float := 0.28466892
def hlgC : Float := 0.55991073

/-- How a light from 0 to 1 is written. A color that the primaries don't reach has a light below 0: it is written as its opposite, but by BT.709 on the straight line that begins
at 0, as the suite of part 3 has it. -/
def Shade.written (own : Shade) (v : Float) : Float :=
  if own.coding.gamma?.isSome then signedPow v own.power else
  let a := v.abs
  let size := match own.coding.transfer with
    | 1 => if v < line709 then slope709 * a else factor709 * Real.pow a own.power - less709
    | 13 => if a ≤ lineSrgb then slopeSrgb * a else factorSrgb * Real.pow a own.power - lessSrgb
    | 16 =>
      let p := Real.pow (a * own.factor) own.power
      Real.pow ((pq1 + pq2 * p) / (1 + pq3 * p)) pq4
    | 17 => Real.pow (a * own.factor) own.power
    | 18 => if a ≤ lineHlg then (3 * a).sqrt else hlgA * Real.ln (12 * a - hlgB) + hlgC
    | _ => a
  if v < 0 then -size else size

def Colors.shade (own : Colors) (intensity : Float) : Shade :=
  let places := own.places
  let same := own.isGray || own.space = 3 || own.primaries = 1 && own.white = 1
  let (r, g, b) := match (if same then none else Primaries.between? ({} : Colors).places places) with
    | some m => (reals m.rows.1, reals m.rows.2.1, reals m.rows.2.2)
    | none => ((1, 0, 0), (0, 1, 0), (0, 0, 1))
  let weights : Triple := match Raster.Coding.luminance? (if own.isGray then ({} : Colors).places else places) with
    | some v => reals v
    | none => (1 / 3, 1 / 3, 1 / 3)
  let exponent := 1.2 * Real.pow 1.111 (Real.ln (intensity / 1000) / Real.ln2)
  let power := match own.gamma?, own.transfer with
    | some g, _ => Float.ofNat g / 10000000
    | none, 1 => 0.45
    | none, 13 => 1 / 2.4
    | none, 16 => 2610 / 16384
    | none, 17 => 1 / 2.6
    | none, _ => 1
  { coding := own, rows := if own.isGray then (weights, weights, weights) else (r, g, b), weights, factor := if own.transfer = 17 then 48 / 52.37 else intensity / 10000, power, whole := 1 / exponent - 1 }

/-- The numbers for a light with the primaries of the coding. -/
def Shade.coded (own : Shade) (light : Triple) : Triple :=
  let light := if own.coding.gamma?.isNone && own.coding.transfer = 18 then
      let y := dot own.weights light
      let k := if y ≤ 0 then 1 else Real.pow y own.whole
      (light.1 * k, light.2.1 * k, light.2.2 * k)
    else light
  (own.written light.1, own.written light.2.1, own.written light.2.2)

/-- The numbers for a light with the primaries of sRGB. -/
def Shade.code (own : Shade) (light : Triple) : Triple := own.coded (dot own.rows.1 light, dot own.rows.2.1 light, dot own.rows.2.2 light)

/-- Makes three planes of three others, sample by sample. -/
@[inline] def changed (planes : Array Plane) (f : Triple → Triple) : Array Plane :=
  let p (c : Nat) : Plane := planes.getD c default
  let (width, height) := ((p 0).width, (p 0).height)
  let new := FloatArray.emptyWithCapacity (width * height)
  let (a, b, c) := (width * height).fold (init := (new, new, new)) fun i _ (a, b, c) =>
    let (x, y, z) := f ((p 0).samples.at_ i, (p 1).samples.at_ i, (p 2).samples.at_ i)
    (a.push x, b.push y, c.push z)
  ((planes.setIfInBounds 0 { width, height, samples := a }).setIfInBounds 1 { width, height, samples := b }).setIfInBounds 2 { width, height, samples := c }

/-- The coding that the samples of an image have when all is done: its own, or where XYB comes with a profile, light with the primaries of sRGB. -/
def Image.coding (own : Image) : Colors :=
  if own.isXyb && (own.colors.hasIcc || own.colors.space = 2) then { transfer := 8, space := if own.colors.isGray then 1 else 0 } else own.colors

/-- The colors of a frame as the image has them (L.1 to L.3). -/
def Image.recolored (own : Image) (isYcbcr : Bool) (planes : Array Plane) : Array Plane :=
  if own.isXyb then
    let cbrt (i : Nat) : Float := Raster.Elementary.cbrt (own.opsin.bias.getD i 0)
    let roots := (cbrt 0, cbrt 1, cbrt 2)
    let shade := own.coding.shade own.tone.intensity
    let scale := 255 / own.tone.intensity
    changed planes fun (x, y, b) => shade.code (own.opsin.light roots scale x y b)
  else if isYcbcr then
    let (half, red, green1, green2, blue) := ((128 / 255 : Float), (1.402 : Float), (0.344136 : Float), (0.714136 : Float), (1.772 : Float))
    changed planes fun (cb, y, cr) =>
      let y := y + half
      (y + red * cr, y - green1 * cb - green2 * cr, y + blue * cb)
  else planes

/-- Colors of ink are drawn on the image where channels have them (L.4). -/
def Image.inked (own : Image) (planes : Array Plane) : Array Plane :=
  (List.range own.extra.size).foldl (init := planes) fun planes i => match (own.extra.getD i default).kind with
    | .spot r g b solidity =>
      let ink := planes.getD (3 + i) default
      let one (v : Float) (p : Plane) : Plane := .make p.width p.height fun x y =>
        let mix := ink.at_ x y * solidity
        mix * v + (1 - mix) * p.at_ x y
      ((planes.modify 0 (one r)).modify 1 (one g)).modify 2 (one b)
    | _ => planes

end JpegXl
