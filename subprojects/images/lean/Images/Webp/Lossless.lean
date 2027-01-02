import Images.Gen.Webp.Lossless
import Images.Limits
import Images.Webp.Bits

/-!
# WebP's lossless format, read (RFC 9649 §3)

`lossless` takes an image from its bytes, which begin with the signature. "Broadly, a WebP lossless image contains header data, transform information, and actual image data." (§3.2) What data say that end early is there up to the last
row that is whole.

An image inside of the format has the same form without a header and without transforms: "The transforms are used only for the main-level ARGB image; the subresolution images (color transform image, entropy image, and predictor image) have no
transforms, not even the 0 bit indicating the end of transforms." (§3.5)
-/

namespace Images.Webp

open Images.Gen.Webp

/-- `DIV_ROUND_UP` (§3.5.1). -/
@[inline] def divRoundUp (num den : Nat) : Nat := (num + den - 1) / den

/-! ## Prefix codes and their lengths (§3.7.2.1) -/

/-- "This variant is used in the special case when only 1 or 2 prefix symbols are in the range [0..255] with code length 1. All other prefix code lengths are implicitly zeros." (§3.7.2.1.1) -/
def simpleLengths (alphabet : Nat) : R (Array Nat) := do
  let num_symbols := (← readBits 1) + 1
  let is_first_8bits ← readBits 1
  let symbol0 ← readBits (1 + 7 * is_first_8bits)
  let code_lengths := (Array.replicate alphabet 0).setIfInBounds symbol0 1
  if num_symbols = 2 then return code_lengths.setIfInBounds (← readBits 8) 1 else return code_lengths

/-- The code lengths of an alphabet, of which `out` are there, from up to `left` codes: "Code [0..15] indicates literal code lengths." "Code 16 repeats the previous nonzero value [3..6] times, that is, 3 + ReadBits(2) times." "Code 17 emits
a streak of zeros of length [3..10], that is, 3 + ReadBits(3) times." "Code 18 emits a streak of zeros of length [11..138], that is, 11 + ReadBits(7) times." (§3.7.2.1.2) Those for which there is no code are zeros. -/
def codeLengths (code : Code) (alphabet : Nat) : (left previous : Nat) → (out : Array Nat) → R (Array Nat)
  | 0, _, out => return out ++ Array.replicate (alphabet - out.size) 0
  | left + 1, previous, out => do
    if out.size = alphabet then return out
    let s ← code.read
    if s < 16 then codeLengths code alphabet left (if s = 0 then previous else s) (out.push s)
    else
      let (value, count) ← match s with
        | 16 => do pure (previous, 3 + (← readBits 2))
        | 17 => do pure (0, 3 + (← readBits 3))
        | _ => do pure (0, 11 + (← readBits 7))
      if alphabet < out.size + count then throw .lengths
      codeLengths code alphabet left previous (out ++ Array.replicate count value)

/-- "First, num_code_lengths specifies the number of code lengths." "The code lengths are themselves encoded using prefix codes; lower-level code lengths, code_length_code_lengths, first have to be read. The rest of those
code_length_code_lengths (according to the order in kCodeLengthCodeOrder) are zeros." "If code 16 is used before a nonzero value has been emitted, a value of 8 is repeated." (§3.7.2.1.2) -/
def normalLengths (alphabet : Nat) : R (Array Nat) := do
  let num_code_lengths := 4 + (← readBits 4)
  let mut code_length_code_lengths := Array.replicate codeLengthCodeOrder.size 0
  for i in [0:num_code_lengths] do
    code_length_code_lengths := code_length_code_lengths.set! codeLengthCodeOrder[i]! (← readBits 3)
  let some code := Code.of? code_length_code_lengths | throw .tree
  let max_symbol ← if (← readBits 1) = 0 then pure alphabet else do
    let length_nbits := 2 + 2 * (← readBits 3)
    pure (2 + (← readBits length_nbits))
  if alphabet < max_symbol then throw .maxSymbol
  codeLengths code alphabet max_symbol 8 #[]

/-- "The prefix code lengths can be coded in two ways. The method used is specified by a 1-bit value." (§3.7.2.1) -/
def readCode (alphabet : Nat) : R Code := do
  let lengths ← if (← readBits 1) = 1 then simpleLengths alphabet else normalLengths alphabet
  match Code.of? lengths with
  | some code => return code
  | none => throw .tree

/-- "For any given pixel (x, y), there is a set of five prefix codes associated with it." "From here on, we refer to this set as a *prefix code group*." (§3.7.2) -/
structure PrefixCodeGroup where
  /-- "Used for green channel, backward-reference length, and color cache." -/
  green : Code
  red : Code
  blue : Code
  alpha : Code
  /-- "Used for backward-reference distance." -/
  distance : Code
deriving Inhabited

/-- The five codes in their order, with the sizes of their alphabets: "G channel: 256 + 24 + color_cache_size", "Other literals (A, R, and B): 256", "Distance code: 40" (§3.7.2.1.2). -/
def readGroup (color_cache_size : Nat) : R PrefixCodeGroup := do
  return { green := ← readCode (256 + lengthCodes + color_cache_size), red := ← readCode 256, blue := ← readCode 256, alpha := ← readCode 256, distance := ← readCode distanceCodes }

/-! ## Lengths and distances (§3.6.2.2) -/

/-- "LZ77 prefix coding divides large integer values into two parts: the _prefix code_ and the _extra bits_." How many bits follow a code, and the value that they are added to. -/
@[inline] def prefixValue (prefix_code : Nat) : Nat × Nat :=
  if prefix_code < 4 then (0, prefix_code + 1)
  else
    let extra_bits := (prefix_code - 2) >>> 1
    (extra_bits, ((2 + (prefix_code &&& 1)) <<< extra_bits) + 1)

@[inline] def readValue (prefix_code : Nat) : R Nat := do
  let (extra_bits, offset) := prefixValue prefix_code
  return offset + (← readBits extra_bits)

/-- "The decoder can convert a distance code distance_code to a scan-line order distance dist as follows:" "Distance codes larger than 120 denote the pixel distance in scan-line order, offset by 120." (§3.6.2.2.1) -/
@[inline] def distanceOf (image_width distance_code : Nat) : Nat :=
  if h : distance_code - 1 < distanceMap.size then
    let (xi, yi) := distanceMap[distance_code - 1]
    let dist := xi + yi * image_width
    if dist < 1 then 1 else dist.toNat
  else distance_code - distanceMap.size

/-! ## The color cache (§3.6.2.3) -/

/-- "Color cache stores a set of colors that have been recently used in the image." "A color cache is an array of size color_cache_size. Each entry stores one ARGB color." -/
structure Cache where
  /-- `color_cache_code_bits`, 0 without a cache. -/
  bits : Nat := 0
  colors : Array UInt32 := #[]
deriving Inhabited

/-- "Colors are looked up by indexing them by (0x1e35a7bd * color) >> (32 - color_cache_code_bits)." -/
@[inline] def cacheIndex (bits : Nat) (color : UInt32) : Nat := ((cacheFactor * color) >>> (32 - bits).toUInt32).toNat

/-- "The state of the color cache is maintained by inserting every pixel, be it produced by backward referencing or as literals, into the cache in the order they appear in the stream." -/
@[inline] def Cache.insert (c : Cache) (color : UInt32) : Cache := match c with
  | { bits, colors } => if bits = 0 then { bits, colors } else { bits, colors := colors.set! (cacheIndex bits color) color }

/-- "First, there is a 1-bit value that indicates if the color cache is used." "However, if this bit is 1, the color cache size is read next:" "In the beginning of decoding or encoding of an image, all entries in all color cache values are set
to zero." -/
def readCache : R Cache := do
  if (← readBits 1) = 0 then return {}
  let bits ← readBits 4
  if bits < 1 || 11 < bits then throw (.cacheBits bits)
  return { bits, colors := .replicate (1 <<< bits) 0 }

/-! ## Pixels (§3.7.2.2.2, §3.7.2.3) -/

/-- Which codes the pixels of an image have: "different blocks of the image can potentially use different entropy codes" (§3.7.1). -/
structure Codes where
  /-- `prefix_code_groups` -/
  groups : Array PrefixCodeGroup
  /-- `prefix_bits`, and how many blocks a row has. -/
  prefix_bits : Nat := 0
  prefix_image_width : Nat := 0
  /-- The meta prefix code of each block. Without any, "there is only one meta prefix code used everywhere in the image" (§3.7.2.2). -/
  meta_ : Array UInt32 := #[]
deriving Inhabited

/-- "Given a pixel (x, y) in the ARGB image, we can obtain the corresponding prefix codes to be used as follows:" (§3.7.2.2.2) -/
@[inline] def Codes.group (c : Codes) (x y : Nat) : PrefixCodeGroup :=
  if c.meta_.size = 0 then c.groups[0]!
  else c.groups[c.meta_[(y >>> c.prefix_bits) * c.prefix_image_width + (x >>> c.prefix_bits)]!.toNat]!

/-- "Copy L pixels (in scan-line order) from the sequence of pixels starting at the current position minus D pixels." -/
def copyPixels (distance : Nat) : (length : Nat) → (out : Array UInt32) → (cache : Cache) → Array UInt32 × Cache
  | 0, out, cache => (out, cache)
  | length + 1, out, cache =>
    let color := out[out.size - distance]!
    copyPixels distance length (out.push color) (cache.insert color)

/-- What follows a symbol of the first code: the pixels with it, and the cache. -/
@[inline] def pixelsOf (g : PrefixCodeGroup) (width total S : Nat) (out : Array UInt32) (cache : Cache) : R (Array UInt32 × Cache) := do
  if S < 256 then
    let red ← g.red.read
    let blue ← g.blue.read
    let alpha ← g.alpha.read
    let color := argb alpha.toUInt8 red.toUInt8 S.toUInt8 blue.toUInt8
    return (out.push color, cache.insert color)
  else if S < 256 + lengthCodes then
    let L ← readValue (S - 256)
    let D := distanceOf width (← readValue (← g.distance.read))
    if out.size < D || total - out.size < L then throw .copy
    return copyPixels D L out cache
  else
    let color := cache.colors[S - (256 + lengthCodes)]!
    return (out.push color, cache)

/-- The pixels of an image up to `total` of them, "in scan-line order", or as many as there are, and why no more. "The end-of-image (EOI) is only implicitly coded into the number of pixels" (§3.8). -/
def readPixels (codes : Codes) (width total : Nat) : (fuel : Nat) → (out : Array UInt32) → (cache : Cache) → Bits → (Array UInt32 × Option Wrong) × Bits
  | 0, out, _, b => ((out, none), b)
  | fuel + 1, out, cache, b =>
    if total ≤ out.size then ((out, none), b)
    else
      let g := codes.group (out.size % width) (out.size / width)
      match g.green.read b with
      | .error why b => ((out, some why), b)
      | .ok S b => match pixelsOf g width total S out cache b with
        | .ok (out, cache) b => readPixels codes width total fuel out cache b
        | .error why b => ((out, some why), b)

/-- `entropy-coded-image = color-cache-info data`: an image inside of another one, which is there whole or not at all. -/
def entropyCodedImage (width height : Nat) : R (Array UInt32) := do
  let cache ← readCache
  let group ← readGroup cache.colors.size
  let ((out, why), b) := readPixels { groups := #[group] } width (width * height) (width * height) #[] cache (← get)
  set b
  match why with
  | some why => throw why
  | none => return out

/-! ## Transforms (§3.5) -/

/-- A transform with its data: "Transform data contains the information required to apply the inverse transform and depends on the transform type." -/
inductive Transform where
  /-- `size_bits`, and "the prediction mode for each block of the image", in the green component. -/
  | predictor (size_bits : Nat) (modes : Array UInt32)
  /-- `size_bits`, and "ColorTransformElement instances, corresponding to each block of the image". -/
  | color (size_bits : Nat) (elements : Array UInt32)
  | subtractGreen
  /-- The colors that indices stand for. -/
  | colorIndexing (color_table : Array UInt32)
deriving Repr, DecidableEq, Inhabited

def Transform.type : Transform → TransformType
  | .predictor .. => .predictor
  | .color .. => .color
  | .subtractGreen => .subtractGreen
  | .colorIndexing .. => .colorIndexing

/-- "In decoding, every final color in the color table can be obtained by adding the previous color component values by each ARGB component separately and storing the least significant 8 bits of the result." (§3.5.4) -/
def summed (deltas : Array UInt32) : Array UInt32 := (deltas.foldl (init := (#[], 0)) fun (out, before) delta => let color := each (· + ·) before delta; (out.push color, color)).1

/-- The data of a transform, for an image of a size. -/
def readTransform (type : TransformType) (width height : Nat) : R Transform := do
  match type with
  | .predictor =>
    let size_bits := (← readBits 3) + 2
    return .predictor size_bits (← entropyCodedImage (divRoundUp width (1 <<< size_bits)) (divRoundUp height (1 <<< size_bits)))
  | .color =>
    let size_bits := (← readBits 3) + 2
    return .color size_bits (← entropyCodedImage (divRoundUp width (1 <<< size_bits)) (divRoundUp height (1 <<< size_bits)))
  | .subtractGreen => return .subtractGreen
  | .colorIndexing =>
    let color_table_size := (← readBits 8) + 1
    return .colorIndexing (summed (← entropyCodedImage color_table_size 1))

/-- How wide the image is behind a transform: "After reading this transform, image_width is subsampled by width_bits. This affects the size of subsequent transforms." (§3.5.4) -/
def Transform.narrowed (t : Transform) (width : Nat) : Nat := match t with
  | .colorIndexing color_table => divRoundUp width (1 <<< widthBits color_table.size)
  | _ => width

/-- "A 1 bit indicates the presence of a transform. Each transform is allowed to be used only once." Those of an image, each with the width that it is for, and the width of the image behind them. -/
def readTransforms (height : Nat) : (fuel width : Nat) → (seen : List (Transform × Nat)) → R (List (Transform × Nat) × Nat)
  | 0, _, _ => throw .transformTwice
  | fuel + 1, width, seen => do
    if (← readBits 1) = 0 then return (seen, width)
    let type := transformTypes[← readBits 2]!
    if seen.any (·.1.type = type) then throw .transformTwice
    let t ← readTransform type width height
    readTransforms height fuel (t.narrowed width) ((t, width) :: seen)

/-- A pixel's block, by the block's number in its row and its row (`block_index`). -/
@[inline] def blockOf (size_bits transform_width x y : Nat) : Nat := (y >>> size_bits) * transform_width + (x >>> size_bits)

/-- What is predicted for a pixel from those before it, in an image with `width` pixels in a row: "the predicted value for the left-topmost pixel of the image is 0xff000000, all pixels on the top row are L-pixel, and all pixels on the leftmost
column are T-pixel." "The pixels on the rightmost column are predicted by using the modes [0..13], just like pixels not on the border, but the leftmost pixel on the same row as the current pixel is instead used as the TR-pixel." That is the
one that follows T-pixel in the scan-line order. A mode is the lowest four bits of the green component. -/
@[inline] def predictedAt (out : Array UInt32) (width x y : Nat) (mode : UInt32) : UInt32 :=
  let i := y * width + x
  if y = 0 then if x = 0 then black else out[i - 1]!
  else if x = 0 then out[i - width]!
  else predicted (mode >>> 8 &&& 15) out[i - 1]! out[i - width]! out[i - width + 1]! out[i - width - 1]!

-- From https://github.com/webmproject/libwebp/blob/v1.6.0/src/dsp/lossless.c#L610-L627
-- From https://github.com/webmproject/libwebp/blob/v1.6.0/src/dec/vp8l_dec.c#L327-L371
/-- Take back a transform of the first rows of an image, whose width before the transform is `width`: "The inverse transforms are applied in the reverse order that they are read from the bitstream, that is, last one first." -/
def Transform.undo (t : Transform) (width rows : Nat) (image : Array UInt32) : Array UInt32 := match t with
  | .predictor size_bits modes =>
    let transform_width := divRoundUp width (1 <<< size_bits)
    Nat.fold rows (init := image) fun y _ out => Nat.fold width (init := out) fun x _ out =>
      let pred := predictedAt out width x y modes[blockOf size_bits transform_width x y]!
      out.modify (y * width + x) fun residual => predictorTransformOutput residual pred
  | .color size_bits elements =>
    let transform_width := divRoundUp width (1 <<< size_bits)
    Nat.fold rows (init := image) fun y _ out => Nat.fold width (init := out) fun x _ out =>
      let cte := ColorTransformElement.of elements[blockOf size_bits transform_width x y]!
      out.modify (y * width + x) (inverseTransform cte)
  | .subtractGreen => image.map addGreenToBlueAndRed
  | .colorIndexing color_table =>
    -- "The values are packed into the green component", the first pixel in the lowest bits.
    let width_bits := widthBits color_table.size
    let bits := 8 >>> width_bits
    let bundled := divRoundUp width (1 <<< width_bits)
    -- "If the index is equal to or larger than color_table_size, the argb color value should be set to 0x00000000 (transparent black)."
    Nat.fold rows (init := Array.emptyWithCapacity (width * rows)) fun y _ out => Nat.fold width (init := out) fun x _ out =>
      let green := (GREEN image[y * bundled + (x >>> width_bits)]!).toNat
      out.push (color_table.getD ((green >>> ((x % 2 ^ width_bits) * bits)) % 2 ^ bits) 0)

/-! ## Images -/

/-- An image: its pixels row by row. -/
structure Picture where
  width : Nat
  height : Nat
  /-- Each as alpha, red, green and blue. -/
  pixels : Array UInt32
  /-- How many rows are there. The pixels of the others are 0, when the data end early or go wrong. -/
  rows : Nat := height
  /-- Why there are no more. -/
  stopped : Option Wrong := none
deriving Repr, Inhabited

/-- `meta-prefix`: "Meta prefix codes may be used _only_ when the image is being used in the role (Section 3.6.1) of an _ARGB image_." "The red and green components of a pixel define a 16-bit meta prefix code used in a particular block of the
ARGB image." (§3.7.2.2) "The number of prefix code groups in the ARGB image can be obtained by finding the _largest meta prefix code_ from the entropy image" (§3.7.2.2.2) -/
def readCodes (image_width image_height color_cache_size : Nat) : R Codes := do
  if (← readBits 1) = 0 then return { groups := #[← readGroup color_cache_size] }
  let prefix_bits := (← readBits 3) + 2
  let prefix_image_width := divRoundUp image_width (1 <<< prefix_bits)
  let prefix_image_height := divRoundUp image_height (1 <<< prefix_bits)
  let entropy_image ← entropyCodedImage prefix_image_width prefix_image_height
  let meta_ := entropy_image.map fun (pixel : UInt32) => (pixel >>> 8) &&& 0xffff
  let num_prefix_groups := (meta_.foldl max 0).toNat + 1
  let mut groups := #[]
  for _ in [0:num_prefix_groups] do groups := groups.push (← readGroup color_cache_size)
  return { groups, prefix_bits, prefix_image_width, meta_ }

/-- `image-stream`: the transforms, and then the pixels, from which the transforms are taken back. -/
def imageStream (width height : Nat) : R Picture := do
  let (transforms, image_width) ← readTransforms height (transformTypes.size + 1) width []
  let cache ← readCache
  let codes ← readCodes image_width height cache.colors.size
  let total := image_width * height
  let ((out, stopped), b) := readPixels codes image_width total total #[] cache (← get)
  set b
  let rows := out.size / image_width
  let pixels := transforms.foldl (fun image (t, width) => t.undo width rows image) (out.take (rows * image_width))
  return { width, height, rows, stopped, pixels := pixels ++ Array.replicate ((height - rows) * width) 0 }

/-- What the header says: "The first 28 bits of the bitstream specify the width and height of the image." (§3.4) -/
structure LosslessHeader where
  width : Nat
  height : Nat
  /-- "The alpha_is_used bit is a hint only and SHOULD NOT impact decoding." -/
  alpha_is_used : Bool
deriving Repr, DecidableEq, Inhabited

def readHeader : R LosslessHeader := do
  if (← readBits 8) ≠ signature then throw .signature
  let width := (← readBits 14) + 1
  let height := (← readBits 14) + 1
  let alpha_is_used := (← readBits 1) = 1
  let version_number ← readBits 3
  if version_number ≠ 0 then throw (.version version_number)
  return { width, height, alpha_is_used }

/-- The header of lossless data. -/
def losslessHeader (data : ByteArray) : Except Wrong LosslessHeader := match readHeader { data } with
  | .ok header _ => .ok header
  | .error why _ => .error why

/-- The image that lossless data are, which begin with the signature; or what is wrong with them, or the limit that the image is beyond. -/
def lossless (data : ByteArray) (limits : Limits := {}) : Except (Wrong ⊕ Limit) Picture := do
  let header ← (losslessHeader data).mapError .inl
  if let some which := limits.beyond? header.width header.height then throw (.inr which)
  match imageStream header.width header.height { data, pos := 40 } with
  | .ok picture _ => return picture
  | .error why _ => throw (.inl why)

end Images.Webp
