import Fonts.Color.Numbers
import Fonts.Gen.Numbers

/-!
# How two pictures are put together

The modes of `PaintComposite` (`colr#compositing-and-blending`, `colr#format-32-paintcomposite`), as W3C's Compositing and Blending Level 1
defines them (sections 9.1, 10.1 and 10.2). Colors have alpha multiplied into them here, and the functions that mix them take them without it.
-/

namespace Fonts.Colr

/-- How much of the source and how much of the backdrop is there with an operator of Porter and Duff: `Fa` and `Fb` of section 9.1. -/
def porterDuff? (mode : Nat) (source backdrop : Rat) : Option (Rat × Rat) :=
  if mode = CompositeMode.COMPOSITE_CLEAR then some (0, 0)
  else if mode = CompositeMode.COMPOSITE_SRC then some (1, 0)
  else if mode = CompositeMode.COMPOSITE_DEST then some (0, 1)
  else if mode = CompositeMode.COMPOSITE_SRC_OVER then some (1, 1 - source)
  else if mode = CompositeMode.COMPOSITE_DEST_OVER then some (1 - backdrop, 1)
  else if mode = CompositeMode.COMPOSITE_SRC_IN then some (backdrop, 0)
  else if mode = CompositeMode.COMPOSITE_DEST_IN then some (0, source)
  else if mode = CompositeMode.COMPOSITE_SRC_OUT then some (1 - backdrop, 0)
  else if mode = CompositeMode.COMPOSITE_DEST_OUT then some (0, 1 - source)
  else if mode = CompositeMode.COMPOSITE_SRC_ATOP then some (backdrop, 1 - source)
  else if mode = CompositeMode.COMPOSITE_DEST_ATOP then some (1 - backdrop, source)
  else if mode = CompositeMode.COMPOSITE_XOR then some (1 - backdrop, 1 - source)
  else if mode = CompositeMode.COMPOSITE_PLUS then some (1, 1)
  else none

/-! ## Modes for each component by itself: `B(Cb, Cs)` of section 10.1 -/

def multiply (b s : Rat) : Rat := b * s
def screen (b s : Rat) : Rat := b + s - b * s
def hardLight (b s : Rat) : Rat := if s ≤ 1 / 2 then multiply b (2 * s) else screen b (2 * s - 1)
def colorDodge (b s : Rat) : Rat := if b = 0 then 0 else if s = 1 then 1 else min 1 (b / (1 - s))
def colorBurn (b s : Rat) : Rat := if b = 1 then 1 else if s = 0 then 0 else 1 - min 1 ((1 - b) / s)
def softLight (b s : Rat) : Rat :=
  if s ≤ 1 / 2 then b - (1 - 2 * s) * b * (1 - b)
  else
    let d := if b ≤ 1 / 4 then ((16 * b - 12) * b + 4) * b else root b
    b + (2 * s - 1) * (d - b)

def separable? (mode : Nat) : Option (Rat → Rat → Rat) :=
  if mode = CompositeMode.COMPOSITE_SCREEN then some screen
  else if mode = CompositeMode.COMPOSITE_OVERLAY then some fun b s => hardLight s b
  else if mode = CompositeMode.COMPOSITE_DARKEN then some min
  else if mode = CompositeMode.COMPOSITE_LIGHTEN then some max
  else if mode = CompositeMode.COMPOSITE_COLOR_DODGE then some colorDodge
  else if mode = CompositeMode.COMPOSITE_COLOR_BURN then some colorBurn
  else if mode = CompositeMode.COMPOSITE_HARD_LIGHT then some hardLight
  else if mode = CompositeMode.COMPOSITE_SOFT_LIGHT then some softLight
  else if mode = CompositeMode.COMPOSITE_DIFFERENCE then some fun b s => max b s - min b s
  else if mode = CompositeMode.COMPOSITE_EXCLUSION then some fun b s => b + s - 2 * b * s
  else if mode = CompositeMode.COMPOSITE_MULTIPLY then some multiply
  else none

/-! ## Modes for all components together: section 10.2 -/

/-- Red, green and blue without alpha. -/
abbrev Rgb := Rat × Rat × Rat

def lum (c : Rgb) : Rat := 3 / 10 * c.1 + 59 / 100 * c.2.1 + 11 / 100 * c.2.2
def least (c : Rgb) : Rat := min c.1 (min c.2.1 c.2.2)
def most (c : Rgb) : Rat := max c.1 (max c.2.1 c.2.2)
def Rgb.map (c : Rgb) (f : Rat → Rat) : Rgb := (f c.1, f c.2.1, f c.2.2)
def sat (c : Rgb) : Rat := most c - least c

def clipColor (c : Rgb) : Rgb :=
  let l := lum c
  let (n, x) := (least c, most c)
  let c := if n < 0 then Rgb.map c fun v => l + (v - l) * l / (l - n) else c
  if x > 1 then Rgb.map c fun v => l + (v - l) * (1 - l) / (x - l) else c

def setLum (c : Rgb) (l : Rat) : Rgb := let d := l - lum c; clipColor (Rgb.map c (· + d))

/-- The components from 0 to `s` in the proportion that they have: the smallest is 0 and the largest `s` then. -/
def setSat (c : Rgb) (s : Rat) : Rgb := let (n, x) := (least c, most c); if x > n then Rgb.map c fun v => (v - n) * s / (x - n) else (0, 0, 0)

def nonseparable? (mode : Nat) : Option (Rgb → Rgb → Rgb) :=
  if mode = CompositeMode.COMPOSITE_HSL_HUE then some fun b s => setLum (setSat s (sat b)) (lum b)
  else if mode = CompositeMode.COMPOSITE_HSL_SATURATION then some fun b s => setLum (setSat b (sat s)) (lum b)
  else if mode = CompositeMode.COMPOSITE_HSL_COLOR then some fun b s => setLum s (lum b)
  else if mode = CompositeMode.COMPOSITE_HSL_LUMINOSITY then some fun b s => setLum b (lum s)
  else none

/-! ## Both together -/

/-- A color without its alpha; a clear one is black.
[`cpal#interpolation-of-colors/27`] -/
def Color.rgb (c : Color) : Rgb := if c.alpha = 0 then (0, 0, 0) else (c.red / c.alpha, c.green / c.alpha, c.blue / c.alpha)

/-- A component of light in sRGB again: its transfer function (CSS Color 4, "sRGB"), to `digits` binary digits. -/
def encoded (x : Rat) : Rat :=
  if x ≤ 31308 / 10000000 then x * 323 / 25
  else
    let power := ((Raster.Real.Interval.pow digits (.point (x.toDyadic digits)) (.point ((5 / 12 : Rat).toDyadic digits))).map middle).getD 0
    power * 211 / 200 - 11 / 200

/-- A color as a client that draws in sRGB takes it: red, green and blue without alpha and with the transfer function again, and alpha, each from 0 to 1. Whether a client wants
that is its matter (`cpal#interpolation-of-colors`, its last paragraphs). -/
def Color.toSrgb (c : Color) : Rat × Rat × Rat × Rat :=
  let (red, green, blue) := c.rgb
  (encoded red, encoded green, encoded blue, c.alpha)

/-- The source on the backdrop with a mode. An operator of Porter and Duff takes a part of each; every other mode mixes the two colors where both
are, and puts the result over the backdrop (`Cr = (1 - αb) Cs + αb B(Cb, Cs)`). A mode that is not known clears both
(`colr#format-32-paintcomposite/7`).
[`colr#compositing-and-blending/8-12,14,16`, `colr#format-32-paintcomposite/6,10`] -/
def composite (mode : Nat) (source backdrop : Color) : Color :=
  match porterDuff? mode source.alpha backdrop.alpha with
  | some (fs, fb) => source.with backdrop fun s b => min 1 (s * fs + b * fb)
  | none =>
    let mixed? : Option Rgb :=
      let (s, b) := (source.rgb, backdrop.rgb)
      match separable? mode with
      | some f => some (f b.1 s.1, f b.2.1 s.2.1, f b.2.2 s.2.2)
      | none => (nonseparable? mode).map fun f => f b s
    match mixed? with
    | none => .clear
    | some m =>
      let both := source.alpha * backdrop.alpha
      let part (s b mixed : Rat) : Rat := s * (1 - backdrop.alpha) + both * mixed + b * (1 - source.alpha)
      { red := part source.red backdrop.red m.1, green := part source.green backdrop.green m.2.1, blue := part source.blue backdrop.blue m.2.2
        alpha := source.alpha + backdrop.alpha - both }

/-- Layers on top of each other as they are drawn without a mode: each is put over those below it (`colr#compositing-and-blending/1`).
[`colr#compositing-and-blending/2-4`] -/
def over (source backdrop : Color) : Color := composite CompositeMode.COMPOSITE_SRC_OVER source backdrop

end Fonts.Colr
