/- Ported from Skia and from Chromium, and under their licenses, which are in `spec-data/skia/m159/LICENSE.md` and `spec-data/chromium/159.0.8154.112/LICENSE.md`. -/
import Images.Browser.Film
import Raster.Blink.Colors

/-!
# The colors of a picture in Chromium (spec 066 FR13, FR15)

Chromium 159.0.8154.112 keeps a picture with its color space and converts it when it is drawn, in Skia's raster pipeline (`Raster.Skia`). Where a profile is no such space, the decoder changes the colors first, with skcms (`Raster.Skcms`), and for 16 bits from all of them.
-/

namespace Images.Browser.Chromium

open Raster
open Images.Bmp (argb)

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/opts/SkRasterPipeline_opts.h#L2812-L2818
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/opts/SkRasterPipeline_opts.h#L3286-L3294
/-- A color whose bytes are multiplied by its alpha as a page gets it from a canvas of Skia's, which Chromium and WebKit have: the nearest one by numbers of 32 bits, and the even one of two. -/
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

/-- What is done with colors that have a profile. Without one all of it is none. -/
structure Change where
  /-- What the decoder makes of the samples of a pixel, as numbers between 0 and 1, when the colors stay as straight as in the file, … -/
  straight? : Option (Skcms.Pixel → UInt32) := none
  /-- … and when it multiplies them by alpha. -/
  multiplied? : Option (Skcms.Pixel → UInt32) := none
  /-- What is done when the picture is drawn, with colors that are multiplied by alpha already or with straight ones, … -/
  drawn? : Option (Bool × (UInt32 → UInt32)) := none
  /-- … what is done when a frame is drawn that `ImageDecoder` gives, which is multiplied by alpha before that, as it was seen, … -/
  framed? : Option (UInt32 → UInt32) := none
  /-- … and with those of a file of 16 bits, which is kept in binary16 until then. -/
  wide? : Option (Skcms.Pixel → UInt32) := none
  /-- What becomes of colors that are multiplied by alpha when the picture is copied into one that has sRGB's, as that of an icon is. Light beyond white is cut then. -/
  copied? : Option (UInt32 → UInt32) := none

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/graphics/decoding_image_generator.cc#L153-L250
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkCodec.cpp#L835-L893
/-- The same for a profile (`SkCodec::applyColorXform`, `DecodingImageGenerator::GetPixels`). `peak` is how bright the brightest light is. -/
def Change.of (profile : Skcms.Profile) (hasAlpha : Bool) (peak : Float32 := 1000) : Change :=
  let colors := Blink.Colors.of profile
  let decoded? (alphaThere : Skcms.Alpha) : Option (Skcms.Pixel → UInt32) := (colors.decoded? true .straight alphaThere).map fun f p =>
    let p := f p
    argb (Skcms.toByte p.a) (Skcms.toByte p.r) (Skcms.toByte p.g) (Skcms.toByte p.b)
  let drawn? := colors.drawn? hasAlpha peak
  let stored (p : Skcms.Pixel) : UInt32 := argb (Skia.Pipeline.toByte p.a) (Skia.Pipeline.toByte p.r) (Skia.Pipeline.toByte p.g) (Skia.Pipeline.toByte p.b)
  let changed (alpha : Skia.AlphaType) : UInt32 → UInt32 := let steps : Skia.Steps := .between colors.space .srgb alpha .multiplied; fun c => if c >>> 24 = 0 then 0 else stored (steps.run (numbersOf c))
  { straight? := decoded? .straight, multiplied? := decoded? (if hasAlpha then .multiplied else .straight)
    drawn? := drawn?.map fun drawn => (drawn.isMultiplied, fun c => if c >>> 24 = 0 then 0 else stored (drawn.run (numbersOf c)))
    framed? := if hasAlpha && (drawn?.any fun drawn => !drawn.isMultiplied) then some (changed .multiplied) else none
    copied? := if colors.space == .srgb then none else some (changed (if hasAlpha then .multiplied else .opaque))
    wide? := (drawn?.filter (·.isWide)).map fun drawn p => stored (drawn.run ⟨Skia.half (p.r * p.a), Skia.half (p.g * p.a), Skia.half (p.b * p.a), Skia.half p.a⟩) }

/-- What becomes of an opaque color: it is decoded by the profile, and drawn. -/
structure Opaque where
  decode? : Option (Skcms.Pixel → UInt32)
  draw : UInt32 → UInt32

def Change.toOpaque (c : Change) : Opaque where
  decode? := match c.drawn? with | some (false, _) => c.straight? | _ => c.multiplied?
  draw := (c.drawn?.map (·.2)).getD id

def Opaque.apply (o : Opaque) (v : UInt32) : UInt32 := match o.decode? with
  | none => o.draw v
  | some f => o.draw (f (numbersOf v))

end Images.Browser.Chromium
