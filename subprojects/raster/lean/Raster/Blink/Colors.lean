import Raster.Color.Skia.ToneMap

/-!
# The colors of a picture in Chromium

What a file says of its colors becomes a color space of Skia's, which a picture keeps until it is drawn. Not every profile has one: then Chromium changes the pixels when it decodes the picture, with skcms, into a space that it can keep. This follows
`skia/ext/color_profile.cc`, `skia/ext/cicp.cc` and `skia/ext/skcolorspace_ext.cc` of Chromium 159.0.8154.112, and for what a page sees `decoding_image_generator.cc` of Blink, `cc/tiles/software_image_decode_cache_utils.cc`, `cc/paint/paint_op.cc`, `ui/gfx/color_space.cc` and
`ui/gfx/tone_map_util.cc`.

Converted from Chromium 159.0.8154.112, from these files:

* <https://github.com/chromium/chromium/blob/159.0.8154.112/skia/ext/color_profile.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/skia/ext/cicp.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/skia/ext/skcolorspace_ext.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/skia/ext/skcolorspace_primaries.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/skia/ext/skcolorspace_trfn.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/ui/gfx/color_space.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/ui/gfx/tone_map_util.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/paint_image.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/paint_op.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/tiles/software_image_decode_cache.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/tiles/software_image_decode_cache_utils.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/graphics/decoding_image_generator.cc>
-/

namespace Raster.Blink

open Raster.Skia (ColorSpace Steps AlphaType ToneMap GainMap Gains)
open Raster.Skcms (Pixel Profile)

/-- `skia::ColorProfile` -/
structure Colors where
  profile : Profile
  /-- The space that a picture has behind the decoder. -/
  space : ColorSpace
  /-- Whether the pixels are in this space as they stand in the file. -/
  isExact : Bool
deriving Inhabited

namespace Colors

/-- `CICPGetSkColorSpace` with sRGB's function in the place of the one that is for videos. -/
def ofCodes? (primaries transfer matrix range : Nat) : Option ColorSpace :=
  if matrix = 0 && range = 1 then ColorSpace.ofCodes? primaries (if [1, 6, 11].contains transfer then 13 else transfer) else none

/-- `ColorProfile::ComputeSkColorSpace` -/
def of (profile : Profile) : Colors :=
  match profile.codePoints?.bind fun (primaries, transfer, matrix, range) => ofCodes? primaries transfer matrix range with
  | some space => { profile, space, isExact := true }
  | none => match ColorSpace.ofProfile? profile with
    | some space => { profile, space, isExact := profile.forward?.isNone }
    | none =>
      -- The same primaries with sRGB's function, which the pixels are changed to.
      let own := .function .srgb
      let space? := if profile.toXyz?.isSome then ColorSpace.ofProfile? { profile with curves? := some (own, own, own) } else none
      { profile, space := space?.getD .srgb, isExact := false }

/-- The colors by an ICC profile, as Chromium's own reader has it. -/
def read? (data : ByteArray) : Option Colors := (Profile.read? true data).map of

/-- `skia::ApproximatelyEqual` -/
def areNear (s t : ColorSpace) : Bool :=
  s == t || s.transfer.kind = .srgbish && t.transfer.kind = .srgbish &&
    ([(s.transfer.g, t.transfer.g), (s.transfer.a, t.transfer.a), (s.transfer.b, t.transfer.b), (s.transfer.c, t.transfer.c), (s.transfer.d, t.transfer.d), (s.transfer.e, t.transfer.e), (s.transfer.f, t.transfer.f)].all fun (a, b) => !(0.001 < (a - b).abs)) &&
    (s.toXyz.numbers.zip t.toXyz.numbers).all fun (a, b) => !(0.01 < (a - b).abs)

/-- Whether a decoder changes the pixels of a file, and how: `isCodec` is for one of Skia's, which leaves out a change that nobody sees. -/
def decoded? (c : Colors) (isCodec : Bool) (alpha alphaThere : Skcms.Alpha) : Option (Pixel → Pixel) :=
  if c.isExact || isCodec && ColorSpace.areAlike c.profile c.space.profile then none else Skcms.bytes? c.profile c.space.profile alpha alphaThere

/-- `SkNamedGamut::kAdobeRGB` -/
def adobeRgb : Skcms.Matrix :=
  let of (v : Nat) : Float32 := v.toFloat32 * (1 / 65536)
  .of (of 0x9c18) (of 0x348d) (of 0x2631) (of 0x4fa5) (of 0xa02c) (of 0x102f) (of 0x04fc) (of 0x0f95) (of 0xbe9c)

/-- The primaries that `gfx::ColorSpace` has names for, in the order in which it looks for them, as matrices: first what a matrix is held against, and then what it becomes. -/
def gamuts : List (Skcms.Matrix × Skcms.Matrix) :=
  let of (number : Nat) : Option (Skcms.Matrix × Skcms.Matrix) := do return (← (ColorSpace.pointsOf? number).bind ColorSpace.ofPoints?, ← ColorSpace.gamutOf? number)
  let own (points : List Float32) (m? : Option Skcms.Matrix := none) : Option (Skcms.Matrix × Skcms.Matrix) := (ColorSpace.ofPoints? points).map fun m => (m, m?.getD m)
  ([1, 4, 5, 6, 7, 8, 9, 10, 11, 12].map of ++ [own [1, 0, 0, 1, 0, 0, 0.34567, 0.35850], own [0.64, 0.33, 0.21, 0.71, 0.15, 0.06, 0.3127, 0.3290] (some adobeRgb),
    own [0.63002, 0.34000, 0.29505, 0.60498, 0.15501, 0.07701, 0.3127, 0.3290], own [0.01, 0.98, 0.01, 0.01, 0.98, 0.01, 0.3127, 0.3290], of 22]).filterMap id

/-- A space that became one of `gfx::ColorSpace` and one of Skia's again, as that of a picture does that is kept until it is drawn: what is near something with a name becomes this. PQ and HLG stay, but not their primaries. -/
def named (s : ColorSpace) : ColorSpace :=
  let parts (t : Skcms.Transfer) : List Float32 := [t.a, t.b, t.c, t.d, t.e, t.f, t.g]
  let areNear (a b : List Float32) : Bool := (a.zip b).all fun (x, y) => (x - y).abs ≤ 0.001
  let known : List Skcms.Transfer := [.srgb, .linear, { g := 1.801 }, { g := 2.2 }, { g := 2.4 }, { g := 2.8 }] ++ [ColorSpace.transferOf? 7, some { g := 1.961 }, ColorSpace.transferOf? 17].filterMap id
  let transfer := if s.transfer.kind = .srgbish then (known.find? fun t => areNear (parts s.transfer) (parts t)).getD s.transfer else s.transfer
  let toXyz := ((gamuts.find? fun (m, _) => areNear s.toXyz.numbers m.numbers).map (·.2)).getD s.toXyz
  (ColorSpace.make? transfer toXyz).getD s

end Colors

/-- What is done when a picture is drawn. What comes out is multiplied by alpha. -/
structure Drawn where
  steps : Steps
  /-- Whether the colors are multiplied by alpha already. -/
  isMultiplied : Bool := false
  toneMap? : Option ToneMap := none
  /-- Whether the picture is kept in binary16 until then, if its file has 16 bits for each color (`SoftwareImageDecodeCache::GetColorTypeForPaintImage`). -/
  isWide : Bool := false
deriving Inhabited

/-- What becomes of a picture whose lights can be brighter than white, or which has curves of its own, on a screen that is no brighter: nothing but the change that every picture gets, or this (`ComputeToneMapInfo`, `DecodeCacheColorConversionIsDestructive`,
`PopulateToneMapAgtmParams`). `peak` is the luminance of the brightest light of the picture. It is kept in its own colors until it is drawn. -/
def Colors.bright? (c : Colors) (hasAlpha : Bool) (peak : Float32) : Option Drawn := do
  let isBright : Bool := c.space.transfer.kind = .pq || c.space.transfer.kind = .hlg
  let gains? := c.profile.gains?.bind Gains.read?
  guard (isBright || gains?.isSome)
  let own : Float32 := if isBright then c.space.transfer.a else 203
  let white := (gains?.map (·.white)).getD own
  let scale := if isBright then own / white else 1
  let given? := gains?.bind (·.map?)
  let headroom := match given? with
    | some m => m.headroom
    | none => if white < peak then Libm.log2f (peak / white) else 0
  let others := (given?.map fun m => m.curves.map (·.headroom)).getD (if headroom == 0 then #[] else #[0])
  let least := match others[0]? with | some h => if h < headroom then h else headroom | none => headroom
  let most := match others.back? with | some h => if headroom < h then h else headroom | none => headroom
  guard (scale != 1 || least != most || 0 < most)
  let toneMap? := if (scale != 1 || least != headroom) && (isBright || given?.isSome) then ToneMap.of? (given?.getD (.ofHeadroom (if 6 < headroom then 6 else headroom))) scale else none
  return { steps := .between (named c.space) .srgb (if hasAlpha then .multiplied else .opaque) .multiplied, isMultiplied := hasAlpha, toneMap?, isWide := isBright && 0 < most }

/-- What is done when a picture is drawn: for one with bright lights see above, none for another that is near sRGB already, and for the others a change from straight colors, which the decoder does (`DecodingImageGenerator::GetPixels`). -/
def Colors.drawn? (c : Colors) (hasAlpha : Bool) (peak : Float32 := 1000) : Option Drawn :=
  c.bright? hasAlpha peak <|> if areNear c.space .srgb then none else some { steps := .between c.space .srgb (if hasAlpha then .straight else .opaque) .multiplied }

/-- The color that is stored, before it is a byte. -/
def Drawn.run (d : Drawn) (p : Pixel) : Pixel := match d.toneMap? with
  | none => d.steps.run p
  | some m => m.back.run (m.lit (m.there.run (d.steps.run p)))

end Raster.Blink
