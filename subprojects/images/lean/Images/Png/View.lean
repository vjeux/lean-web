import Images.Png.Animation
import Images.Png.Color

/-!
# Showing an image (PNG 3 §11.3.4, §13.6, §13.10 to §13.17)

"A viewer presents an image to the user as close to the appearance of the original source image as it can achieve." (§4.2) The formulas of the text for it are in
`Images.Gen.Png.Formulas`. Here is what of a datastream goes into them.
-/

namespace Images.Png

open Images.Gen.Png

/-! ## The size of a pixel (§11.3.4.3, §13.6) -/

/-- How large a pixel is meant to be: "The pHYs chunk specifies the intended pixel size or aspect ratio for display of the image." (§11.3.4.3) -/
structure PixelSize where
  /-- How many pixels one unit has, across and down. -/
  perUnitX : Nat
  perUnitY : Nat
  /-- Whether the unit is the metre: "When the unit specifier is 0, the pHYs chunk defines pixel aspect ratio only; the actual size of the pixels remains unspecified."
  (§11.3.4.3) -/
  isMetre : Bool
deriving Repr, DecidableEq

/-- "If the pHYs chunk is not present, pixels are assumed to be square, and the physical size of each pixel is unspecified." (§11.3.4.3) -/
def Reading.pixelSize (r : Reading) : PixelSize :=
  match r.find? fun | .pHYs x => some x | _ => none with
  | some x => ⟨x.pixelsPerUnitXAxis, x.pixelsPerUnitYAxis, UnitSpecifier.of? x.unitSpecifier = some .metre⟩
  | none => ⟨1, 1, false⟩

/-- How much an image is expanded across and down to have the shape that is meant, on a display with so many pixels in one unit across and down. "Where the pixel aspect ratio
of the display differs from the aspect ratio of the physical pixel dimensions defined in the PNG datastream, viewers are strongly encouraged to rescale images for proper
display." (§13.6) "If the PNG pHYs chunk is present, the APNG images and their x_offset and y_offset values must be scaled in the same way as the main image. Conceptually, such scaling
occurs while mapping the output buffer onto the canvas." (§11.3.6.3) "One reasonable way for viewers to handle a difference between the pixel aspect ratios of the image and the display is to expand the image either
horizontally or vertically, but not both." (§13.6) -/
def PixelSize.expansion (size : PixelSize) (displayX displayY : Rat) : Rat × Rat :=
  let image := Viewer.imageRatio size.perUnitY size.perUnitX
  let display := Viewer.displayRatio displayY displayX
  (Viewer.scaleX image display, Viewer.scaleY display image)

/-- spec 066 FR1: "When the pHYs chunk has a unit specifier of 0 (unit is unknown), the behavior of a decoder may depend on the ratio of the two pixels-per-unit values, but
should not depend on their magnitudes. For example, a pHYs chunk containing (ppuX, ppuY, unit) = (2, 1, 0) is equivalent to one containing (1000, 500, 0); both are equally valid
indications that the image pixels are twice as tall as they are wide." (§13.6) -/
theorem PixelSize.expansion_of_ratio (x y k : Nat) (hk : 0 < k) (displayX displayY : Rat) :
    PixelSize.expansion ⟨k * x, k * y, false⟩ displayX displayY = PixelSize.expansion ⟨x, y, false⟩ displayX displayY := by
  have h : ((k * y : Nat) : Rat) / ((k * x : Nat) : Rat) = (y : Rat) / x := by
    have hk' : (k : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hk)
    by_cases hx : x = 0
    · subst hx; simp [Rat.div_def]
    · have hx' : (x : Rat) ≠ 0 := by exact_mod_cast hx
      push_cast
      grind
  simp only [expansion, Viewer.imageRatio, h]

/-! ## What a sample shows (§13.12, §13.13) -/

/-- A sample of the image as one of the frame buffer: "The first line converts an integer sample into a normalized floating point value (in the range 0.0 to 1.0), the second
converts to a value proportional to the desired display output intensity, the third accounts for the display system's transfer function, and the fourth converts to an
integer frame buffer sample. Zero raised to any positive power is zero." (§13.13) "For color images, the entire calculation is performed separately for R, G, and B values."
(§13.13) "where integer_sample is the sample value from the datastream, framebuf_sample is the value to write into the frame buffer, and MAX_FRAMEBUF_SAMPLE is the maximum value of a
frame buffer sample (255 for 8-bit, 31 for 5-bit, etc)." (§13.13) "The display transfer function can typically be approximated by a power function with exponent display_exponent, in which
case the second and third lines can be merged into:" (§13.13) that is taken here. `pow` is the power, as exactly as somebody needs it. "In practice, it is often difficult to determine what value of display exponent should be used." (§13.13) "A display
exponent of 2.2 should be used unless detailed calibration measurements are available for the particular CRT used." (§13.13) -/
def frameBufferSample (pow : Rat → Rat → Rat) (sample sampleDepth : Nat) (gamma : Rat) (bufferDepth : Nat) (displayExponent : Rat := 22 / 10) : Int :=
  let shown := Viewer.displayInputOfPower pow (Viewer.sample sampleDepth sample) gamma displayExponent
  Viewer.frameBufferSample shown (2 ^ bufferDepth - 1 : Nat)

/-- The same when the user wishes the image darker or lighter: "Alternatively, an application may wish to allow the user to adjust the appearance of the displayed image by influencing the
gamma value. For example, the user could manually set a parameter user_exponent which defaults to 1.0, and the application could set:" (§13.13) "The user would set user_exponent greater than 1 to darken the mid-level tones, or less than 1 to lighten them."
(§13.13) -/
def frameBufferSampleForUser (pow : Rat → Rat → Rat) (sample sampleDepth : Nat) (gamma userExponent : Rat) (bufferDepth : Nat)
    (displayExponent : Rat := 22 / 10) : Int :=
  frameBufferSample pow sample sampleDepth (Viewer.gammaForUser gamma userExponent) bufferDepth displayExponent

/-! ## What is behind the image (§11.3.4.1, §13.15, §13.16) -/

/-- The background color that a datastream has: "The bKGD chunk specifies a default background color to present the image against. If there is any other preferred background,
either user-specified or part of a larger page (as in a browser), the bKGD chunk should be ignored." (§11.3.4.1) "Viewers that have a specific background against which to present the
image (such as web browsers) should ignore the bKGD chunk, in effect overriding bKGD with their preferred background color or background image." (§13.15) "If a bKGD chunk exists, it may be
used to fill the canvas if there is no preferable background." (§4.9.4) "For color types 0 and 4 (greyscale, greyscale with alpha), the
value is the grey level to be used as background in the range 0 to (2^{bitdepth})-1. For color types 2 and 6 (truecolor, truecolor with alpha), the values are the color to be
used as background, given as RGB samples in the range 0 to (2^{bitdepth})-1. In each case, for consistency, two bytes per sample are used regardless of the image bit depth. If
the image bit depth is less than 16, the least significant bits are used. Encoders should set the other bits to 0, and decoders must mask the other bits to 0 before the value is
used." (§11.3.4.1)

"The background color given by the bKGD chunk is not to be considered transparent, even if it happens to match the color given by the tRNS chunk (or, in the case of an
indexed-color image, refers to a palette index that is marked as transparent by the tRNS chunk). Otherwise one would have to imagine something "behind the background" to
composite against." (§13.15) -/
def Reading.background? (r : Reading) : Option Pixel := do
  let h ← r.header?
  let image := r.imageOf h .empty
  match ← r.find? fun | .bKGD x => some x | _ => none with
  | .colorTypes0And4 grey => some ⟨h.masked grey, h.masked grey, h.masked grey, h.most⟩
  | .colorTypes2And6 red green blue => some ⟨h.masked red, h.masked green, h.masked blue, h.most⟩
  | .colorType3 index => some { image.colorOf index with alpha := h.most }

/-- "When no other information is available, a medium grey such as 153 in the 8-bit sRGB color space would be a reasonable choice. Transparent black or white text and dark drop
shadows, which are common, would all be legible against this background." (§13.15) -/
def reasonableBackground : Pixel := ⟨153, 153, 153, 255⟩

/-- Whether every pixel of an image is fully transparent or fully opaque because of how its transparency is written: "Even if the decoder does not implement true compositing logic, it is
simple to deal with images that contain only zero and one alpha values. (This is implicitly true for greyscale and truecolor PNG datastreams that use a tRNS chunk; for indexed-color PNG
datastreams it is easy to check whether the tRNS chunk contains any values other than 0 and 255.)" (§13.16) -/
def Image.isMasked (image : Image) : Bool :=
  match image.header.type, image.transparency with
  | .greyscale, _ | .truecolor, _ | .indexedColor, none => true
  | .indexedColor, some (.colorType3 alphas) => alphas.all fun alpha => alpha = 0 || alpha = 255
  | _, _ => false

/-- A pixel on a background without compositing: "In this simple case, transparent pixels are replaced by the background color, while others are unchanged. If a decoder contains
only this much transparency capability, it should deal with a full alpha channel by treating all nonzero alpha values as fully opaque or by dithering." (§13.16) -/
def Pixel.orBackground (pixel background : Pixel) : Pixel := if pixel.alpha = 0 then background else pixel

/-! ## Suggested palettes (§11.3.4.2, §11.3.4.4, §13.17) -/

/-- Colors that an image can be shown with on a display that has only so many. "The color samples are not premultiplied by alpha, nor are they precomposited against any background."
(§11.3.4.4) "Entries in sPLT use the same gamma value and chromaticity values as the PNG image, but may fall outside the range of values used in the color space of the PNG image; for
example, in a greyscale PNG image, each sPLT entry would typically have equal red, green, and blue values, but this is not required." (§11.3.4.4) -/
structure SuggestedPalette where
  /-- "The palette name may aid the choice of the appropriate suggested palette when more than one appears in a PNG datastream." (§11.3.4.4) `none` is that of `PLTE`. -/
  name : Option ByteArray
  /-- "An alpha value of 0 means fully transparent. An alpha value of 255 (when the sPLT sample depth is 8) or 65535 (when the sPLT sample depth is 16) means fully opaque."
  (§11.3.4.4) -/
  sampleDepth : Nat
  /-- The colors, and how often each is used: "Each frequency value is proportional to the fraction of the pixels in the image for which that palette entry is the closest match in
  RGBA space, before the image has been composited against any background." (§11.3.4.4) "Each entry is proportional to the fraction of pixels in the image that have that palette
  index; the exact scale factor is chosen by the encoder." (§11.3.4.2) "Zero is a valid frequency meaning that the color is "least important" or that it is rarely, if ever, used."
  (§11.3.4.4) `none` is unknown: "When all the frequencies are zero, they are meaningless, that is to say, nothing may be
  inferred about the actual frequencies with which the colors appear in the PNG image." (§11.3.4.4) -/
  colors : List (Pixel × Option Nat)

/-- The palettes that a datastream suggests: "Suggested palettes may appear as sPLT chunks in any PNG datastream, or as a PLTE chunk in truecolor PNG datastreams." (§12.5) "If this
method is used, the histogram (frequencies) should appear in a separate hIST chunk. The PLTE chunk does not include transparency information." (§12.5) "If present, it provides a suggested
set of colors (from 1 to 256) to which the truecolor image can be quantized if it cannot be displayed directly." (§11.2.2) "In particular, the palette is 8 bits deep even when it is a
suggested quantization of a 16-bit truecolor image." (§11.2.2) "The hIST chunk gives the approximate usage frequency of each color in the palette." (§11.3.4.2) -/
def Reading.suggestedPalettes (r : Reading) : List SuggestedPalette :=
  let own := match r.known.bind (·.type?), r.find? fun | .PLTE x => some x.entries | _ => none with
    | some .truecolor, some entries | some .truecolorWithAlpha, some entries =>
      let histogram := r.find? fun | .hIST x => some x.frequency | _ => none
      [⟨none, 8, entries.toList.mapIdx fun i entry => (⟨entry.red, entry.green, entry.blue, 255⟩, histogram.bind (·[i]?))⟩]
    | _, _ => []
  own ++ r.chunks.toList.filterMap fun
    | .sPLT x =>
      let isMeaningful := x.entries.any (·.frequency != 0)
      some ⟨some x.paletteName, x.sampleDepth, x.entries.toList.map fun entry =>
        (⟨entry.red, entry.green, entry.blue, entry.alpha⟩, if isMeaningful then some entry.frequency else none)⟩
    | _ => none

/-- A palette at another sample depth: "Suggested palettes with a sample depth different from what the decoder needs can be converted using sample depth rescaling (see 13.12 Sample
depth rescaling)." (§13.17) -/
def SuggestedPalette.rescaled (palette : SuggestedPalette) (depth : Nat) : SuggestedPalette :=
  let up (sample : Nat) := scale sample (2 ^ palette.sampleDepth - 1) (2 ^ depth - 1)
  { palette with sampleDepth := depth, colors := palette.colors.map fun (p, uses) => (⟨up p.red, up p.green, up p.blue, up p.alpha⟩, uses) }

/-- A palette on a background of one color: "When the background is a solid color, the viewer should composite the image and the suggested palette against that color, then quantize the
resulting image to the resulting RGB palette." (§13.17) -/
def SuggestedPalette.on (palette : SuggestedPalette) (background : Pixel) : SuggestedPalette :=
  { palette with colors := palette.colors.map fun (p, uses) => (p.over (2 ^ palette.sampleDepth - 1) background, uses) }

/-- The palette without its least-used colors, so that at most so many are left: "If the viewer has a shortfall of only a few colors, it is usually adequate to drop the least-used
colors from the palette." (§13.17) -/
def SuggestedPalette.mostUsed (palette : SuggestedPalette) (count : Nat) : SuggestedPalette :=
  { palette with colors := (palette.colors.mergeSort fun a b => b.2.getD 0 ≤ a.2.getD 0).take count }

/-- The palette of an image with a transparent color for a background of one color: "To do this, the palette entry closest to the tRNS color should be replaced with the desired background
color; or alternatively a palette entry for the background color can be added, if the viewer can handle more colors than there are PLTE entries." (§13.17) It is added here, before all
others. -/
def SuggestedPalette.withBackground (palette : SuggestedPalette) (background : Pixel) : SuggestedPalette :=
  { palette with colors := (background, none) :: palette.colors }

/-! ## How often a palette entry is used (§11.3.4.2) -/

/-- How many pixels of an image have each index of its palette. -/
def Image.uses (image : Image) : List Nat :=
  let h := image.header
  let indices := (List.range h.height).flatMap fun y => (List.range h.width).map fun x => h.sample image.scanlines x y 0
  (List.range image.palette.size).map indices.count

/-- Whether a histogram can be that of an image with a palette: "Histogram entries are approximate, with the exception that a zero entry specifies that the corresponding palette entry is not
used at all in the image. A histogram entry shall be nonzero if there are any pixels of that color." (§11.3.4.2) -/
def Image.mayHaveHistogram (image : Image) (frequencies : Array Nat) : Bool :=
  image.uses.length = frequencies.size && (image.uses.zip frequencies.toList).all fun (uses, frequency) => uses = 0 || frequency != 0

/-! ## What else a datastream says (§11.3.4.5, §11.3.5.1) -/

/-- The Exif data of an image, and whether their numbers are little-endian: "The first two bytes of data are either "II" for little-endian (Intel) or "MM" for big-endian (Motorola) byte
order." (§11.3.4.5.2) "The eXIf chunk contains metadata concerning the original image data. If the image has been edited subsequent to creation of the Exif profile, this data might no longer
apply to the PNG image data. It is recommended that unless a decoder has independent knowledge of the validity of the Exif data, the data should be considered to be of historical value
only." (§11.3.4.5) Data that begin with neither of the two say nothing. -/
def Reading.exif? (r : Reading) : Option (ByteArray × Bool) :=
  r.find? fun
    | .eXIf x =>
      let start := x.exifProfile.extract 0 4
      if start = eXIf.littleEndian then some (x.exifProfile, true) else if start = eXIf.bigEndian then some (x.exifProfile, false) else none
    | _ => none

/-- When the image was changed: "The tIME chunk gives the time of the last image modification (not the time of initial image creation)." (§11.3.5.1) "Universal Time (UTC) should be specified
rather than local time. The tIME chunk is intended for use as an automatically-applied time stamp that is updated whenever the image data are changed." (§11.3.5.1) -/
def Reading.modified? (r : Reading) : Option tIME := r.find? fun | .tIME x => some x | _ => none

end Images.Png
