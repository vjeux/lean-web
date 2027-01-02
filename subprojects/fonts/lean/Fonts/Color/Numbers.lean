import Fonts.Gen.Cpal
import Fonts.Gen.Colr
import Fonts.Link
import Raster.Real.Elementary
import Raster.Curve

/-!
# Numbers and colors of color glyphs

Colors of `CPAL` are in sRGB with its transfer function, and everything that is done with them is done with light: without that function, and
with alpha multiplied into each component (`cpal#interpolation-of-colors`). Roots, angles and powers are no fractions, so they are computed to
`digits` binary digits; everything else is exact.
-/

namespace Fonts.Colr

open Raster

/-- How many binary digits a number has that is no fraction. -/
def digits : Nat := 96

/-- The middle of what bounds a number. -/
def middle (x : Real.Interval) : Rat := (x.low.toRat + x.high.toRat) / 2

private def near (x : Rat) : Dyadic := x.toDyadic digits

/-- The square root of a number that is not below 0. -/
def root (x : Rat) : Rat := ((Real.sqrt digits (near x)).map middle).getD 0

/-- The cosine and the sine of an angle, where 1 is 180°. They are exact for a multiple of a right angle. -/
def cosSin (angle : Rat) : Rat × Rat :=
  let quarters := angle * 2
  if quarters.den = 1 then match quarters.num % 4 with
    | 0 => (1, 0)
    | 1 => (0, 1)
    | 2 => (-1, 0)
    | _ => (0, -1)
  else match Real.sinCos digits (near (angle * middle ((Real.pi digits).interval digits))) with
    | some (sin, cos) => (middle cos, middle sin)
    | none => (1, 0)

/-- The angle of a point from the direction of x, against the clock, from 0 to before 2, where 1 is 180°. The origin has the angle 0. -/
def angleOf (x y : Rat) : Rat :=
  if y = 0 then if x < 0 then 1 else 0
  else if x = 0 then if y < 0 then 3 / 2 else 1 / 2
  else match Real.arctan2 digits (near y) (near x) with
    | some a =>
      let own := middle a / middle ((Real.pi digits).interval digits)
      if own < 0 then own + 2 else own
    | none => 0

/-! ## Colors -/

/-- A color as light: red, green and blue without the transfer function, each multiplied by alpha, and alpha. All are from 0 to 1. -/
structure Color where
  red : Rat := 0
  green : Rat := 0
  blue : Rat := 0
  alpha : Rat := 0
deriving Repr, DecidableEq, Inhabited

/-- Nothing at all. -/
def Color.clear : Color := {}

def Color.map (c : Color) (f : Rat → Rat) : Color := ⟨f c.red, f c.green, f c.blue, f c.alpha⟩
def Color.with (a b : Color) (f : Rat → Rat → Rat) : Color := ⟨f a.red b.red, f a.green b.green, f a.blue b.blue, f a.alpha b.alpha⟩

/-- A component of sRGB as light: the inverse of its transfer function (CSS Color 4, "sRGB").
[`cpal#interpolation-of-colors/14`] -/
def light (x : Rat) : Rat :=
  if x ≤ 4045 / 100000 then x * 25 / 323
  else
    let base := near ((x + 55 / 1000) / (1055 / 1000))
    ((Real.Interval.pow digits (.point base) (.point (near (12 / 5)))).map middle).getD 0

/-- An entry of `CPAL` with an alpha of the paint, multiplied with its own (`cpal#interpolation-of-colors`,
`colr#color-references-colorstop-and-colorline`). An alpha that is not from 0 to 1 is cut
(`colr#color-references-colorstop-and-colorline/7`).
[`colr#color-references-colorstop-and-colorline/6,8`, `cpal#interpolation-of-colors/23,24`, `cpal#palette-entries-and-color-records/8,9`,
`otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/32,33`] -/
def Color.of (red green blue alpha : Nat) (more : Rat := 1) : Color :=
  let a : Rat := (alpha : Rat) / 255 * max 0 (min 1 more)
  { red := light ((red : Rat) / 255) * a, green := light ((green : Rat) / 255) * a, blue := light ((blue : Rat) / 255) * a, alpha := a }

/-- A color with less of it: all of its light and its alpha by the same part. -/
def Color.times (c : Color) (part : Rat) : Color := c.map (· * part)

/-- What is between two colors, for `t` from 0 to 1: each component by itself, on light and with alpha multiplied into it
(`cpal#interpolation-of-colors/20,22`).
[`cpal#interpolation-of-colors/6,25,26`] -/
def mix (a b : Color) (t : Rat) : Color := a.with b fun x y => x + (y - x) * t

/-- A palette of a font, and the color of the text around it. -/
structure Palette where
  entries : Array (Nat × Nat × Nat × Nat) := #[]
  foreground : Color := { alpha := 1 }
deriving Inhabited

/-- The color with a number, or that of the text for 0xFFFF (`colr#colors-and-solid-color-fills`, `colr#colors-and-solid-color-fills/3`). A
number that the palette does not have is none.
[`colr#baseglyph-and-layer-records/16`, `colr#color-references-colorstop-and-colorline/1-4,9`, `colr#colors-and-solid-color-fills/1,2,4-6,8,9`, `cpal#colr-and-cpal/2`] -/
def Palette.color? (p : Palette) (index : Nat) (alpha : Rat := 1) : Option Color :=
  if index = 0xFFFF then some (p.foreground.times (max 0 (min 1 alpha)))
  else p.entries[index]?.map fun (red, green, blue, own) => .of red green blue own alpha

/-- The palette with a number (`cpal#palette-entries-and-color-records`): so many records from the first one that it has.
[`cpal#/1,3,7-13,17,18`, `cpal#palette-entries-and-color-records/1-4`, `cpal#palette-table-header/1`, `svg#color-palettes/3`] -/
def _root_.Fonts.Cpal.Header.palette? (h : Cpal.Header) (k : Nat) : Read (Option (Array (Nat × Nat × Nat × Nat))) := do
  if k ≥ h.numPalettes then return none
  let first ← h.colorRecordIndices.get k
  let records ← h.colorRecordsArrayOffset.get
  some <$> (Array.range h.numPaletteEntries).mapM fun i => do
    let r ← records.colorRecords.get (first + i)
    return (r.red, r.green, r.blue, r.alpha)

end Fonts.Colr
