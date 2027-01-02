import Fonts.Gen.Bitmap

/-!
# Glyphs as bitmaps: `EBDT`, `EBLC` and `EBSC`, and `CBDT` with `CBLC`

Where the image of a glyph is. The tables are in `Fonts.Gen.Bitmap`. -/

namespace Fonts.Bitmap

/-- An image in `EBDT` or `CBDT`: its format, where it begins there, and its size. -/
structure ImagePlace where
  format : Nat
  offset : Nat
  size : Nat
deriving Repr, DecidableEq, Inhabited

/-- How many images a subtable is about; `glyphCount` is how many glyphs its range has. -/
def IndexSubtable.imageCount (glyphCount : Nat) : IndexSubtable → Nat
  | .format1 t => t.sbitOffsets.count - 1
  | .format2 _ => glyphCount
  | .format3 t => t.sbitOffsets.count - 1
  | .format4 t => t.glyphArray.count - 1
  | .format5 t => t.numGlyphs

/-- Where an image of a subtable is, by its place among the glyphs. An image reaches up to where the next one begins
(`eblc#indexsubtable-formats/27`), and one of size 0 is none.
[`eblc#indexsubtable-formats/1-3,5,6,9-26,28-30,32,33`] -/
def IndexSubtable.image (t : IndexSubtable) (glyphCount k : Nat) : Read ImagePlace := do
  if k ≥ t.imageCount glyphCount then throw "an index beyond the end of an array"
  let between (h : IndexSubHeader) (offset : Nat → Read Nat) : Read ImagePlace := do
    let (first, next) := (← offset k, ← offset (k + 1))
    if next < first then throw "the offsets of images are not in order"
    return ⟨h.imageFormat, h.imageDataOffset + first, next - first⟩
  let every (h : IndexSubHeader) (size : Nat) : ImagePlace := ⟨h.imageFormat, h.imageDataOffset + k * size, size⟩
  match t with
  | .format1 t => between t.header t.sbitOffsets.get
  | .format2 t => return every t.header t.imageSize
  | .format3 t => between t.header t.sbitOffsets.get
  | .format4 t => between t.header fun k => return (← t.glyphArray.get k).sbitOffset
  | .format5 t => return every t.header t.imageSize

/-! ## What is in an image -/

/-- The bit at a place of an image, counted from the first one of the first byte (`ebdt#format-1-small-metrics-byte-aligned-data`): the most
significant bit of a byte comes first.
[`ebdt#format-1-small-metrics-byte-aligned-data/2`] -/
def bitAt (data : Bytes) (k : Nat) : Read Nat := do return (← data.u8 (k / 8)) / 2 ^ (7 - k % 8) % 2

/-- The value of a pixel, from 0 for white to `2 ^ bitDepth - 1` for black (`ebdt#glyph-bitmap-data-formats`): its bits are next to each other. A
row begins with a new byte in formats that are byte-aligned, and right behind the row before it in the others
(`ebdt#format-2-small-metrics-bit-aligned-data`).
[`ebdt#format-1-small-metrics-byte-aligned-data/3,4`, `ebdt#format-2-small-metrics-bit-aligned-data/1-3`, `ebdt#glyph-bitmap-data-formats/3,4`, `eblc#table-structure/24`] -/
def valueAt (data : Bytes) (isByteAligned : Bool) (bitDepth width row column : Nat) : Read Nat := do
  let bits := width * bitDepth
  let start := row * (if isByteAligned then (bits + 7) / 8 * 8 else bits) + column * bitDepth
  (List.range bitDepth).foldlM (fun value k => return 2 * value + (← bitAt data (start + k))) 0

/-- Which formats of images are byte-aligned. -/
def isByteAligned (imageFormat : Nat) : Bool := imageFormat = 1 || imageFormat = 6

/-- A pixel of a color image with 32 bits as red, green, blue and alpha: the file has blue first, then green, red and alpha. The colors are multiplied by alpha and in sRGB (`cbdt#uncompressed-color-bitmaps`). Every pixel has whole bytes, so that
a row begins right behind the one before it in both kinds of formats.
[`cbdt#uncompressed-color-bitmaps/1-3`] -/
def colorAt (data : Bytes) (_isByteAligned : Bool) (width row column : Nat) : Read (Nat × Nat × Nat × Nat) := do
  let k := 4 * (row * width + column)
  return (← data.u8 (k + 2), ← data.u8 (k + 1), ← data.u8 k, ← data.u8 (k + 3))

/-- The part of a composite image that a component covers: its top left corner is at its offsets from the left and the top
(`ebdt#table-structure`). A pixel is black where one of the components has it so, and what is beyond the edges is cut off (`docs/open-points.md`).
[`ebdt#table-structure/13,16`] -/
def componentAt (xOffset yOffset : Int) (width height : Nat) (row column : Nat) : Option (Nat × Nat) :=
  let (r, c) := ((row : Int) - yOffset, (column : Int) - xOffset)
  if 0 ≤ r ∧ r < height ∧ 0 ≤ c ∧ c < width then some (r.toNat, c.toNat) else none

/-- What an image can be: pixels in the format of the table, or PNG with all that ISO/IEC 15948 has, whose colors are sRGB whatever its chunks
say (`cbdt#compressed-color-bitmaps`).
[`cbdt#compressed-color-bitmaps/1,4`] -/
inductive ImageData where
  | pixels (imageFormat : Nat) (data : Bytes)
  | components (all : List EbdtComponent)
  | png (data : Bytes)

/-- The data behind the metrics of an image, by its format. Formats 3 and 4 are none of OpenType's (`ebdt#format-3-obsolete`,
`ebdt#format-4-not-supported-metrics-in-eblc-compressed-data`).
[`cbdt#table-structure/3-5`, `cbdt#uncompressed-color-bitmaps/4`, `ebdt#format-1-small-metrics-byte-aligned-data/1`, `ebdt#format-3-obsolete/1`,
`ebdt#format-4-not-supported-metrics-in-eblc-compressed-data/1,2`, `ebdt#format-5-metrics-in-eblc-bit-aligned-image-data-only/1`, `ebdt#format-8-small-metrics-component-data/1`,
`ebdt#format-9-big-metrics-component-data/1`, `ebdt#table-structure/3-5`] -/
def ImageData.read (imageFormat : Nat) (b : Bytes) : Read ImageData := do
  match imageFormat with
  | 1 | 2 => return .pixels imageFormat (← b.drop 5)
  | 5 => return .pixels imageFormat b
  | 6 | 7 => return .pixels imageFormat (← b.drop 8)
  | 8 => return .components (← (← GlyphBitmapFormat8.read b).components.toArray).toList
  | 9 => return .components (← (← GlyphBitmapFormat9.read b).components.toArray).toList
  | 17 => do let n ← b.u32 5; return .png (← b.sub 9 n)
  | 18 => do let n ← b.u32 8; return .png (← b.sub 12 n)
  | 19 => do let n ← b.u32 0; return .png (← b.sub 4 n)
  | _ => throw "an unknown format of a bitmap"

/-- A flag of a strike by its bit (`eblc#table-structure`): 0 for metrics of text that goes across, and 1 for those of text that goes down.
[`cblc/BitmapSize record/12`, `eblc#table-structure/27`] -/
def BitmapSize.flagsBit (s : BitmapSize) (k : Nat) : Bool := (s.flags % 0x100).toNat.testBit k

/-- Where an image is from the origin of its glyph, and how far the pen goes on, in pixels: to its left edge, up to its upper edge, and the advance. For text that goes down the origin is that of such text (`eblc#table-structure`). -/
structure Placement where
  left : Int
  top : Int
  advance : Nat
deriving Repr, DecidableEq, Inhabited

/-- The place of small metrics, which are for one direction of text alone: that of the strike (`eblc#table-structure`, `ebdt#table-structure`). For text that goes down the first bearing is that of the upper edge. A strike with both flags or with none
counts as one for text that goes across (`docs/open-points.md`).
[`cbdt#glyph-metrics/4,5`, `ebdt#table-structure/10,11`, `eblc#table-structure/42,43`] -/
def SmallGlyphMetrics.place? (m : SmallGlyphMetrics) (s : BitmapSize) (isVertical : Bool) : Option Placement :=
  if isVertical ≠ (!s.flagsBit 0 && s.flagsBit 1) then none
  else some (if isVertical then ⟨m.bearingY, m.bearingX, m.advance⟩ else ⟨m.bearingX, m.bearingY, m.advance⟩)

/-- The place of big metrics, which are for both.
[`cbdt#glyph-metrics/1-3`, `ebdt#table-structure/7,8`, `eblc#table-structure/39,40`] -/
def BigGlyphMetrics.place (m : BigGlyphMetrics) (isVertical : Bool) : Placement :=
  if isVertical then ⟨m.vertBearingX, m.vertBearingY, m.vertAdvance⟩ else ⟨m.horiBearingX, m.horiBearingY, m.horiAdvance⟩

/-- How many pixels can be looked at for a glyph: components can be inside of each other, and each glyph has 255 by 255 at most. -/
def mostPixels : Nat := 2 ^ 24

/-! ## Which strike is used -/

/-- The strikes for a size in the order in which they fit it, by the sizes that the font has across and up (`cbdt#scaling-behavior/3`): that size itself, then the larger ones from the smallest on, and then the smaller ones from the largest on.
The first of them that has the glyph is used.
[`cbdt#scaling-behavior/2`, `eblc#table-structure/19`] -/
def strikesFor (sizes : List (Nat × Nat)) (ppemX ppemY : Nat) : List Nat :=
  let isLargeEnough (s : Nat × Nat) : Bool := s.1 ≥ ppemX && s.2 ≥ ppemY
  let isAsGood (a b : Nat × Nat) : Bool := match isLargeEnough a, isLargeEnough b with
    | true, true => a.1 + a.2 ≤ b.1 + b.2
    | true, false => true
    | false, true => false
    | false, false => a.1 + a.2 ≥ b.1 + b.2
  (sizes.zipIdx.mergeSort fun a b => isAsGood a.1 b.1).map (·.2)

/-- What a font says of a size that is made from the images of another one (`ebsc#formats`): the strike with these images, if there is one.
[`ebsc#/3`, `ebsc#formats/4,6,7`] -/
def ScalingTable.substitute? (t : ScalingTable) (ppemX ppemY : Nat) : Read (Option (Nat × Nat)) := do
  return ((← t.strikes.toArray).toList.find? fun s => s.ppemX = ppemX ∧ s.ppemY = ppemY).map fun s => (s.substitutePpemX, s.substitutePpemY)

/-- A metric of such a size: in the proportion of the two sizes in its direction, rounded to whole pixels.
[`ebsc#formats/8,10`] -/
def scaled (value : Int) (ppem substitutePpem : Nat) : Int :=
  if substitutePpem = 0 then value else (((value * ppem : Int) : Rat) / substitutePpem + 1 / 2).floor

end Fonts.Bitmap
