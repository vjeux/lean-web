/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. What is for Chromium and what is from libpng is ported from other files, and is under the notices in `spec-data/skia/m159/`, `spec-data/chromium/159.0.8154.112/`, `spec-data/libpng/1.6.59/` and `spec-data/libpng/1.6.40/`, which say what is from where. -/
import Images.Bmp.Inside
import Raster.Blink.Colors
import Raster.Color.Lcms.Transform
import Raster.Color.Qcms.Transform

/-!
# How browsers turn the samples of a PNG file into colors (spec 066 FR9, FR15)

PNG 3 says what the numbers of a file mean (§11.3.2, §13.13, §13.14), and not with which arithmetic that is computed. Each browser has its own, whose results differ by a step or more:

* Chromium 159.0.8154.112 keeps the picture with its color space and converts it when it is drawn, in Skia's raster pipeline (`Raster.Skia`). Where a profile is no such space, the decoder changes the colors first, with skcms (`Raster.Skcms`), and for 16 bits from all of them;
* Firefox 162.0.2 has tables of libpng 1.6.59 for a gamma alone (`png.c`), and its own library qcms (`Raster.Qcms`) for anything else, which changes colors before they are multiplied by alpha;
* WebKit at 89ba57fa has the tables of the system's libpng, 1.6.40 here, and the system's Little CMS for a profile (`Raster.Lcms`), which changes colors that are multiplied by alpha already. It doesn't look at primaries or at the numbers of H.273.
-/

namespace Images.Png.Browser

open Raster
open Raster.Real (Interval binary64)
open Images.Bmp (argb)

/-- x to the power y as a number of binary64, for x between 0 and 1: what a C library gives, but for its last bit. -/
def power (x y : Rat) : Float :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1
  else match (Raster.Real.ofRat 90 x).pow 80 (Raster.Real.ofRat 90 y) with
    | some i => .ofBits (binary64.bitsOf (binary64.nearest i.low)).toUInt64
    | none => 0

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

/-! ## Color modules -/

/-- Three bytes of a color changed, and its alpha as it is. Clear pixels stay clear, whatever a profile makes of black: no browser shows it. -/
def onBytes (f : UInt8 → UInt8 → UInt8 → UInt8 × UInt8 × UInt8) (c : UInt32) : UInt32 :=
  if c >>> 24 = 0 then 0 else
    let (r, g, b) := f (c >>> 16).toUInt8 (c >>> 8).toUInt8 c.toUInt8
    argb (c >>> 24).toUInt8 r g b

/-- A color multiplied by its alpha, and back, as Firefox does it (`PremultiplyChunkFallback`, `UnpremultiplyChunkFallback` in `Swizzle.cpp`). -/
def multiplied (c : UInt32) : UInt32 :=
  let a := c >>> 24
  let of (shift : UInt32) : UInt8 := let v := (c >>> shift &&& 255) * a + 128; ((v + v >>> 8) >>> 8).toUInt8
  argb a.toUInt8 (of 16) (of 8) (of 0)
def divided (c : UInt32) : UInt32 :=
  let a := c >>> 24
  if a = 0 then 0 else
    let of (shift : UInt32) : UInt8 := (((c >>> shift &&& 255) * (0xFF00FF / a) + 0x8000) >>> 16).toUInt8
    argb a.toUInt8 (of 16) (of 8) (of 0)
/-- And back as the canvas of Chromium and WebKit has it: the nearest color by numbers of 32 bits, and the even one of two. -/
def raised (c : UInt32) : UInt32 :=
  let a := c >>> 24
  if a = 0 then 0 else if a = 255 then c else
    let over : Float32 := 1 / (a.toFloat32 * (1 / 255))
    let of (shift : UInt32) : UInt8 := Raster.Skia.Pipeline.toByte ((c >>> shift &&& 255).toFloat32 * (1 / 255) * over)
    argb a.toUInt8 (of 16) (of 8) (of 0)

/-- Red, green, blue and alpha as numbers between 0 and 1. -/
def numbersOf (c : UInt32) : Skcms.Pixel :=
  let of (shift : UInt32) : Float32 := (c >>> shift &&& 255).toFloat32 * (1 / 255)
  ⟨of 16, of 8, of 0, of 24⟩

/-- What a browser does with the colors of a file besides the gamma that libpng corrects. -/
inductive Change where
  /-- Nothing. -/
  | none
  /-- Chromium: what its decoder makes of the samples of a pixel, as numbers between 0 and 1, when the colors stay as straight as in the file and when it multiplies them by alpha, and what is done when the picture is drawn, with colors that are multiplied by alpha already or with straight ones, and with those of a file of 16 bits that is kept in binary16 until then. -/
  | blink (straight? multiplied? : Option (Skcms.Pixel → UInt32)) (drawn? : Option (Bool × (UInt32 → UInt32))) (wide? : Option (Skcms.Pixel → UInt32))
  /-- Firefox: what qcms makes of a straight color. With a profile for gray this comes before all else, and otherwise behind the filter that puts colors between those of an interlaced image. -/
  | qcms (isGray : Bool) (change : UInt32 → UInt32)
  /-- WebKit: what Little CMS makes of a color that is multiplied by alpha. -/
  | lcms (change : UInt32 → UInt32)

/-- What changes the straight colors of a frame before it is laid on others, in Chromium. -/
def Change.isNone : Change → Bool
  | .none => true
  | _ => false

/-- What Chromium does with colors by a profile (`SkCodec::applyColorXform`, `DecodingImageGenerator::GetPixels`). -/
def Change.ofSkcms (profile : Skcms.Profile) (hasAlpha : Bool) (peak : Float32) : Change :=
  let colors := Blink.Colors.of profile
  let decoded? (alphaThere : Skcms.Alpha) : Option (Skcms.Pixel → UInt32) := (colors.decoded? true .straight alphaThere).map fun f p =>
    let p := f p
    argb (Skcms.toByte p.a) (Skcms.toByte p.r) (Skcms.toByte p.g) (Skcms.toByte p.b)
  let drawn? := colors.drawn? hasAlpha peak
  let stored (p : Skcms.Pixel) : UInt32 := argb (Skia.Pipeline.toByte p.a) (Skia.Pipeline.toByte p.r) (Skia.Pipeline.toByte p.g) (Skia.Pipeline.toByte p.b)
  let wide? := (drawn?.filter (·.isWide)).map fun drawn p => stored (drawn.run ⟨Skia.half (p.r * p.a), Skia.half (p.g * p.a), Skia.half (p.b * p.a), Skia.half p.a⟩)
  .blink (decoded? .straight) (decoded? (if hasAlpha then .multiplied else .straight))
    (drawn?.map fun drawn => (drawn.isMultiplied, fun c => if c >>> 24 = 0 then 0 else stored (drawn.run (numbersOf c)))) wide?

/-- The same by qcms; none where there is no way, and then libpng corrects the gamma. -/
def Change.ofQcms? (profile : Qcms.Profile) : Option Change :=
  if profile.gray?.isSome then (Qcms.gray? profile).map fun f => .qcms true (onBytes fun v _ _ => let v := f v; (v, v, v))
  else (Qcms.rgb? profile).map fun f => .qcms false (onBytes f)

/-- And by Little CMS. -/
def Change.ofLcms? (profile : ByteArray) : Option Change := (Lcms.way? profile).map fun way => .lcms (onBytes way.apply)

end Images.Png.Browser
