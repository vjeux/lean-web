import Codecs.Vp8.Decode
import Images.Png.Animation
import Images.Webp.File
import Images.Webp.Lossless

/-!
# What a WebP file shows (RFC 9649 §2.5 to §2.7)

`File.picture` is a still image, and `File.play` the canvas of an animated one after each of its frames. A pixel has alpha, red, green and blue with 8 bits each, whose colors are not multiplied by the alpha value.
-/

namespace Images.Webp

open Images.Gen.Webp

/-- Why there is no picture. -/
inductive Stop where
  | file (why : Unreadable)
  /-- The data of a 'VP8L' chunk, or those of an alpha chunk, are wrong before the first pixel. -/
  | lossless (why : Wrong)
  | lossy (why : Codecs.End Codecs.Vp8.Error)
  /-- A bitstream has another size than the canvas or its frame. The text doesn't say what happens then. -/
  | size
  /-- An alpha chunk has a compression method that there is none of. -/
  | alpha
  | limit (which : Limit)
deriving Repr, DecidableEq

/-! ## Colors of a lossy image (§2.5) -/

-- From https://github.com/webmproject/libwebp/blob/v1.6.0/src/dsp/yuv.h#L69-L86
/-- "To convert to RGB, Recommendation 601 [REC601] SHOULD be used. Applications MAY use another conversion method, but visual results may differ among decoders." These are its factors for luma from 16 to 235 and chroma from 16 to 240 with 14
bits, of which 6 are left at the end, as libwebp has them, which browsers use (`spec-data/libwebp/1.6.0/LICENSE.md`). -/
def ofYuv (y u v : UInt32) : UInt32 :=
  let times (a factor : UInt32) : Int32 := ((a * factor) >>> 8).toInt32
  let y := times y 19077
  let clip (x : Int32) : UInt8 := if x < 0 then 0 else if (255 : Int32) < x >>> 6 then 255 else (x >>> 6).toUInt32.toUInt8
  argb 255 (clip (y + times v 26149 - 14234)) (clip (y - times u 6419 - times v 13320 + 8708)) (clip (y + times u 33050 - 17685))

-- From https://github.com/webmproject/libwebp/blob/v1.6.0/src/dsp/upsampling.c#L41-L101
-- From https://github.com/webmproject/libwebp/blob/v1.6.0/src/dec/io_dec.c#L65-L119
/-- A chroma sample for a pixel: there is one for four of them, and it stands in the middle. So 9 of 16 parts are the nearest sample, 3 each the ones beside and above or below it, and 1 the one between those. At the edges the nearest one
stands for those that are not there. This is libwebp's way (`spec-data/libwebp/1.6.0/LICENSE.md`); RFC 6386 leaves it open. -/
def chromaAt (plane : Codecs.Plane) (x y : Nat) : UInt32 :=
  let beside (i size : Nat) : Nat := if i % 2 = 1 then min (i / 2 + 1) (size - 1) else i / 2 - 1
  let (cx, cy) := (x / 2, y / 2)
  let (hx, vy) := (beside x plane.width, beside y plane.height)
  let at_ (x y : Nat) : UInt32 := plane.samples[y * plane.width + x]!.toUInt32
  (9 * at_ cx cy + 3 * at_ hx cy + 3 * at_ cx vy + at_ hx vy + 8) >>> 4

/-- "The VP8 specification describes how to decode the image into Y'CbCr format." -/
def ofFrame (frame : Codecs.Frame) : Picture :=
  let (width, height) := (frame.width, frame.height)
  match frame.planes with
  | #[luma, u, v] =>
    { width, height, pixels := Nat.fold height (init := Array.emptyWithCapacity (width * height)) fun y _ out => Nat.fold width (init := out) fun x _ out =>
        out.push (ofYuv luma.samples[y * width + x]!.toUInt32 (chromaAt u x y) (chromaAt v x y)) }
  | _ => { width := 0, height := 0, pixels := #[] }

/-- The picture of a 'VP8 ' chunk: "Note that the VP8 frame header contains the VP8 frame width and height." -/
def lossy (data : ByteArray) (limits : Limits) : Except Stop Picture := do
  -- A key frame has its size in the seventh to tenth byte, 14 bits for each (RFC 6386 §9.1).
  let two (i : Nat) : Nat := ((data[i]?.getD 0).toNat + 256 * (data[i + 1]?.getD 0).toNat) % 2 ^ 14
  if let some which := limits.beyond? (two 6) (two 8) then throw (.limit which)
  let decoded := Codecs.Vp8.decode data Codecs.Vp8.start
  match decoded.output.2 with
  | some frame => return ofFrame frame
  | none => throw (.lossy decoded.ended)

/-! ## Transparency of a lossy image (§2.7.1.2) -/

/-- What an alpha value is predicted from, by its filtering method: 0, "predictor = A", "predictor = B", "predictor = clip(A + B - C)", where A is to its left, B above it and C between them. "There are special cases for the left-most and top-most pixel
positions. For example, the top-left value at location (0, 0) uses 0 as the predictor value." "For horizontal or gradient filtering methods, the left-most pixels at location (0, y) are predicted using the location (0, y-1) just above." "For
vertical or gradient filtering methods, the top-most pixels at location (x, 0) are predicted using the location (x-1, 0) on the left." -/
@[inline] def alphaPredictor (method : Nat) (values : ByteArray) (width x y : Nat) : UInt8 :=
  let i := y * width + x
  let (left, above) := (fun (_ : Unit) => values[i - 1]!, fun (_ : Unit) => values[i - width]!)
  if method = 0 || x = 0 && y = 0 then 0
  else if y = 0 then left ()
  else if x = 0 then above ()
  else match method with
    | 1 => left ()
    | 2 => above ()
    | _ => clamp ((left ()).toNat + (above ()).toNat - values[i - width - 1]!.toNat)

/-- "The final value is derived by adding the decompressed value X to the predictor and using modulo-256 arithmetic to wrap the [256..511] range into the [0..255] one:" -/
def unfiltered (method width height : Nat) (data : ByteArray) : ByteArray :=
  Nat.fold height (init := ByteArray.emptyWithCapacity (width * height)) fun y _ out => Nat.fold width (init := out) fun x _ out =>
    out.push (alphaPredictor method out width x y + data[y * width + x]!)

/-- What an encoder has for these values: each less its predictor. -/
def filtered (method width height : Nat) (values : ByteArray) : ByteArray :=
  Nat.fold height (init := ByteArray.emptyWithCapacity (width * height)) fun y _ out => Nat.fold width (init := out) fun x _ out =>
    out.push (values[y * width + x]! - alphaPredictor method values width x y)

/-- The alpha values of the rows of an image that are there, and why no more if some are missing. "Raw data: This consists of a byte sequence of length = width * height, containing all the 8-bit transparency values in scan order." "Lossless format compression: The byte sequence is a
compressed image-stream (as described in Section 3) of implicit dimensions width x height." "the transparency information must be extracted from the green channel of the ARGB quadruplet." What the preprocessing was changes nothing:
"Decoders are not required to use this information in any specified way." -/
def alphaValues (a : ALPH) (width height : Nat) : Except Stop (ByteArray × Option Wrong) := do
  let (data, rows, stopped) ← match a.compressionMethod with
    | 0 =>
      let rows := min height (a.alphaBitstream.size / width)
      pure (a.alphaBitstream, rows, if rows < height then some .end else none)
    | 1 => match imageStream width height { data := a.alphaBitstream } with
      | .ok image _ => pure (image.pixels.foldl (fun out pixel => out.push (GREEN pixel)) (.emptyWithCapacity (width * height)), image.rows, image.stopped)
      | .error why _ => throw (.lossless why)
    | _ => throw .alpha
  return (unfiltered a.filteringMethod width rows data, stopped)

/-- With other alpha values. A row without them is not there. -/
def Picture.withAlpha (p : Picture) (alpha : ByteArray) (stopped : Option Wrong) : Picture :=
  { p with rows := alpha.size / p.width, stopped, pixels := p.pixels.mapIdx fun i pixel => if h : i < alpha.size then alpha[i].toUInt32 <<< 24 ||| (pixel &&& 0x00ffffff) else 0 }

/-! ## Pictures -/

/-- The picture of image data. A lossless one has its transparency itself, as the note in §2.7.1.2 says, and an alpha chunk beside it is not looked at. -/
def ImageData.picture (d : ImageData) (limits : Limits := {}) : Except Stop Picture := do
  if d.isLossless then
    match lossless d.bitstream limits with
    | .ok picture => return picture
    | .error (.inl why) => throw (.lossless why)
    | .error (.inr which) => throw (.limit which)
  else
    let picture ← lossy d.bitstream limits
    match d.alpha with
    | none => return picture
    | some alpha =>
      let (values, stopped) ← alphaValues alpha picture.width picture.height
      return picture.withAlpha values stopped

/-- A still image. Its bitstream has the size of the canvas. -/
def File.picture (f : File) (limits : Limits := {}) : Except Stop Picture := do
  let some data := f.still | throw (.file .noImage)
  let picture ← data.picture limits
  if f.canvas?.any fun size => size ≠ (picture.width, picture.height) then throw .size
  return picture

/-! ## Animations (§2.7.1.1, §2.7.2) -/

/-- "Given that each of the R, G, B, and A channels is 8 bits and the RGB channels are _not premultiplied_ by alpha, the formula for blending 'dst' onto 'src' is:" `blend.A = src.A + dst.A * (1 - src.A / 255)`, and the colors in the same way, each
weighted by its alpha value, or 0 where `blend.A` is 0. Each is the nearest whole number. "Alpha-blending SHOULD be done in linear color space by taking into account the color profile" is what `light` is for. -/
def blend (light : Option Png.Light) (src dst : UInt32) : UInt32 :=
  if ALPHA src = 255 then src else
    let of (p : UInt32) : Png.Pixel := ⟨(RED p).toNat, (GREEN p).toNat, (BLUE p).toNat, (ALPHA p).toNat⟩
    let p := light.elim ((of src).over 255 (of dst)) ((of src).overInLight · 255 (of dst))
    argb p.alpha.toUInt8 p.red.toUInt8 p.green.toUInt8 p.blue.toUInt8

/-- "The X coordinate of the upper left corner of the frame is Frame X * 2", and so on: its left column, its top row, its width and its height. -/
def frameRectangle (own : ANMF) : Nat × Nat × Nat × Nat := (2 * own.frameX, 2 * own.frameY, own.frameWidthMinusOne + 1, own.frameHeightMinusOne + 1)

/-- A canvas with other pixels in a rectangle, as far as it is on the canvas. "The rendering of the decoded frame begins at the Cartesian coordinates (2 * Frame X, 2 * Frame Y), using the top-left corner of the canvas as the origin." -/
def Picture.fill (canvas : Picture) (own : ANMF) (pixel : (x y : Nat) → (before : UInt32) → UInt32) : Picture :=
  let (left, top, width, height) := frameRectangle own
  { canvas with pixels := Nat.fold (min height (canvas.height - top)) (init := canvas.pixels) fun y _ out => Nat.fold (min width (canvas.width - left)) (init := out) fun x _ out =>
      out.modify ((top + y) * canvas.width + left + x) (pixel x y) }

/-- The background color, "in [Blue, Green, Red, Alpha] byte order", which is that of a pixel here. -/
def background (control : ANIM) : UInt32 := control.backgroundColor.toUInt32

/-- The canvas after a frame. -/
structure Shown where
  canvas : Picture
  /-- "The canvas is displayed for Frame Duration milliseconds." -/
  duration : Nat
deriving Repr, Inhabited

/-- An animation as it is shown. -/
structure Animation where
  /-- "The number of times to loop the animation. If it is 0, this means infinitely." That is none here. -/
  plays : Option Nat
  /-- The frames of one time, which are the same each time: "The canvas is cleared at the start of each loop." -/
  shown : Array Shown
  /-- Why there are no more frames, if one is wrong. -/
  stopped : Option Stop := none
deriving Repr, Inhabited

/-- What a frame makes of the canvas: "0: Use alpha-blending. After disposing of the previous frame, render the current frame on the canvas using alpha-blending." "1: Do not blend. After disposing of the previous frame, render the current frame on the
canvas by overwriting the rectangle covered by the current frame." -/
def Picture.draw (canvas : Picture) (own : ANMF) (image : Picture) (light : Option Png.Light) : Picture :=
  canvas.fill own fun x y before =>
    let pixel := image.pixels[y * image.width + x]!
    if own.blendingMethod then pixel else blend light pixel before

/-- Frame after frame. "Before rendering each frame, the previous frame's Disposal method is applied": "0: Do not dispose. Leave the canvas as is." "1: Dispose to the background color. Fill the _rectangle_ on the canvas covered by the _current frame_ with
the background color". -/
def playFrames (color : UInt32) (light : Option Png.Light) (limits : Limits) : List (ANMF × ImageData) → (canvas : Picture) → (out : Array Shown) → Array Shown × Option Stop
  | [], _, out => (out, none)
  | (own, data) :: rest, canvas, out => match data.picture limits with
    | .error why => (out, some why)
    | .ok image =>
      let (_, _, width, height) := frameRectangle own
      if (image.width, image.height) ≠ (width, height) then (out, some .size)
      else
        let drawn := canvas.draw own image light
        let next := if own.disposalMethod then drawn.fill own fun _ _ _ => color else drawn
        playFrames color light limits rest next (out.push { canvas := drawn, duration := own.frameDuration })

/-- An animated image: "The process begins with creating a canvas using the dimensions given in the 'VP8X' Chunk". "At the beginning of each loop iteration, the canvas is filled using the background color from the 'ANIM' Chunk or an application-defined
color." The color is `color`, and without one that of the file, though "Viewer applications SHOULD treat the background color value as a hint and are not required to use it." -/
def File.play (f : File) (color : Option UInt32 := none) (light : Option Png.Light := none) (limits : Limits := {}) : Except Stop Animation := do
  let (some control, some (width, height)) := (f.animation, f.canvas?) | throw (.file .noImage)
  if let some which := limits.beyond? width height f.frames.size then throw (.limit which)
  let color := color.getD (background control)
  let (shown, stopped) := playFrames color light limits f.frames.toList { width, height, pixels := .replicate (width * height) color } #[]
  return { plays := if control.loopCount = 0 then none else some control.loopCount, shown, stopped }

end Images.Webp
