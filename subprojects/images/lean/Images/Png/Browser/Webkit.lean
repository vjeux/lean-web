/- Ported from WebKit, and under its licenses, which are in `spec-data/webkit/2413/LICENSE.md`. -/
import Images.Browser.Chromium
import Images.Browser.Webkit
import Images.Png.Browser.Spaces

/-!
# What WebKit makes of a PNG file (spec 066 FR9, FR12, FR13, FR15)

WebKit at 89ba57fa has `PNGImageDecoder.cpp` around the libpng of the system, 1.6.40 here. It reads each frame as a file of its own with a second reader of libpng, and shows the static image when something is wrong. Its canvas is Skia's, as Chromium's is.
-/

namespace Images.Png.Browser.Webkit

open Images.Gen.Png
open Images.Bmp (Picture argb)
open Images.Browser
open Images.Browser.Chromium (raised)
open Images.Browser.Webkit (floored change?)

/-! ## Files -/

/-- A file up to its image data. -/
structure Opened extends Begun where
  said : Said
  together : Libpng.Together
  /-- What a profile makes of colors that are multiplied by alpha. -/
  change? : Option (UInt32 → UInt32)

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L298-L436
/-- A file, if it is one here. -/
def open? (data : ByteArray) : Option Opened := do
  let own ← begun? data
  let h := own.header
  let said ← own.front.foldlM (init := ({ header := h } : Said)) fun s c => Libpng.chunk s false c
  guard (!(h.type = .indexedColor && said.palette.isNone) && h.width * h.height < 2 ^ 29 && h.width ≤ 1000000 && h.height ≤ 1000000)
  let together := Libpng.Together.of own
  return { own with said, together, change? := (if together.isSpoiled then none else together.profile?).bind Images.Browser.Webkit.change? }

/-! ## Pictures -/

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L462-L562
/-- The pixels of some image data with the size in the header, not multiplied by alpha yet, and whether a line has a filter that isn't one. A frame is kept as rows of samples that are 0 at first, and without one for alpha such a pixel is black. -/
def kept (own : Opened) (h : Header) (run : Run) (isFrame : Bool := false) : Array UInt32 × Bool :=
  let s := { own.said with header := h }
  let rows := Libpng.rows true run.chunks (sizesOf h)
  let read := Read.of h rows.data rows.given
  let count := if h.type = .truecolor || h.type = .truecolorWithAlpha then 3 else 1
  let significant := (s.significant.map fun b => (b.extract 0 count).toList.foldl (fun n v => max n v.toNat) 0).getD 0
  let gamma := if own.together.isSpoiled then none else own.together.gamma
  let colors := Colors.of s (Libpng.tonesOf false gamma significant (h.bitDepth = 16)) true
  (paint h (colors.pixel read.lines) (if isFrame && !s.hasAlpha then 0xff000000 else 0) read.count, read.isOdd)

/-- A color as it is in a picture: multiplied by alpha, and then changed by Little CMS. -/
def Opened.stored (own : Opened) (c : UInt32) : UInt32 := match own.change? with
  | some change => change (floored c)
  | none => floored c

/-- The static image. -/
def Opened.still (own : Opened) : Picture :=
  let (pixels, _) := kept own own.header own.run
  { width := own.header.width, height := own.header.height, pixels := if own.said.hasAlpha || own.change?.isSome then converted (fun c => raised (own.stored c)) pixels else pixels }

/-! ## Frames -/

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/graphics/ImageBackingStore.h#L165-L189
/-- One color over another in WebKit, where only the one below is multiplied by alpha (`blendPixel`). -/
def overStore (own below : UInt32) : UInt32 :=
  let a := own >>> 24
  if a = 0 then below else if a = 255 || below >>> 24 = 0 then floored own else
    let rest := 255 - a
    (a + rest * (below >>> 24) / 255) <<< 24 ||| bytewise (fun s d => (s * a + d * rest) / 255) (own &&& 0xffffff) (below &&& 0xffffff)

/-- What there is of a file with an animation: the canvas of each frame, or the one that is left when something is wrong (`fallbackNotAnimated`). -/
structure Store where
  frames : Array (fcTL × Picture) := #[]
  /-- The static image, which lies in the place of the first frame. -/
  static : Picture
  isLost : Bool := false
  next : Nat := 0
  control : Option fcTL := none
  run : Run := { next := 0 }

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L880-L1010
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L1060-L1077
/-- A frame is through (`processingFinish`): its data as an image of their own, laid on the canvas that the one before leaves (`initFrameBuffer`, `paintFrame`). -/
def Store.finish (own : Store) (file : Opened) (count : Nat) : Store := match own.control with
  | none => own
  | some c =>
    let s := file.said
    let h := sizedAs s.header c
    let own := { own with control := none }
    let (pixels, isOdd) := kept { file with said := { s with significant := none } } h own.run true
    if isOdd || !(Libpng.rows true own.run.chunks (sizesOf h)).isEnded then { own with isLost := true }
    else if count ≤ own.frames.size then own
    else
      let before := own.frames.toList.zipIdx.reverse.find? fun ((c, _), i) => i = 0 || c.dispose_op ≠ 2
      let ground := match before with
        | none => own.static
        | some ((c, p), i) => if c.dispose_op = 0 then p else if i = 0 || isFull s.header c then emptyOf s.header else clear p c
      let p := onto ground c.x_offset c.y_offset c.width c.height pixels (if c.blend_op = 1 && s.hasAlpha then overStore else fun own _ => floored own)
      -- All of the rectangle is changed then, also where the frame has left what was there.
      let p := match file.change? with
        | some change =>
          let part := (Array.range (c.width * c.height)).map fun i => p.pixels[(c.y_offset + i / c.width) * p.width + c.x_offset + i % c.width]?.getD 0
          onto p c.x_offset c.y_offset c.width c.height (converted change part) fun own _ => own
        | none => p
      { own with frames := own.frames.push (c, p) }

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L653-L839
/-- One chunk behind the image data (`readChunks`). -/
def Store.chunk (file : Opened) (count : Nat) (own : Store) (c : Found) : Store :=
  if own.isLost || !c.isRight then own else match nameOf c.type with
  | "fcTL" =>
    if c.length ≠ 26 then own else
      let own := own.finish file count
      let s := file.said
      match controlFrom c.data with
      | some control =>
        if own.isLost || control.sequence_number ≠ own.next || !isInside s.header control || 2 < control.dispose_op || 1 < control.blend_op then { own with isLost := true }
        else { own with next := own.next + 1, control := some control, run := { next := 0 } }
      | none => own
  | "fdAT" =>
    if c.length < 4 || own.control.isNone then own
    else if Raster.bigEndian c.data 0 4 ≠ own.next then { own with isLost := true }
    else let data := c.data.extract 4 c.data.size; { own with next := own.next + 1, run := { own.run with data := own.run.data ++ data, chunks := own.run.chunks ++ [data] } }
  | _ => own

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L596-L614
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L1014-L1084
/-- The frames of a file with `acTL`, and whether they are an animation. -/
def Opened.frames (own : Opened) (count : Nat) : List (fcTL × Option Picture) × Bool :=
  let h := own.header
  let run := own.run
  let (pixels, isOdd) := kept own h run
  let static : Picture := { width := h.width, height := h.height, pixels := converted own.stored pixels }
  -- The first frame's chunk is looked at as the others are, but for its size.
  let front := own.front.filter fun c => nameOf c.type = "fcTL" && c.length = 26 && c.isRight
  let start : Store := front.foldl (init := { static, isLost := isOdd }) fun store c => match controlFrom c.data with
    | some control => if store.isLost || control.sequence_number ≠ store.next || h.width < control.x_offset + control.width || h.height < control.y_offset + control.height || 2 < control.dispose_op || 1 < control.blend_op then { store with isLost := true } else { store with next := store.next + 1, frames := #[(control, static)] }
    | none => store
  let behind := own.chunks.toList.drop run.next
  let store := behind.foldl (Store.chunk own count) start
  let store := if behind.any (nameOf ·.type = "IEND") then store.finish own count else store
  if store.isLost || store.frames.size ≠ count then ([((store.frames[0]?.map (·.1)).getD default, some ((store.frames[0]?.map (·.2)).getD static))], false)
  else (store.frames.toList.map fun (c, p) => (c, some p), true)

/-! ## A page -/

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L244-L256
/-- What a page has of a file. An animation has fewer than 2¹⁸ frames. -/
def film? (data : ByteArray) : Option Film := (open? data).map fun own => match own.front.findSome? fun c => (countsOf c).filter (·.1 < 2 ^ 18) with
  | none => { still := own.still }
  | some (count, plays) =>
    let show_ (p : Picture) : Picture := { p with pixels := converted raised p.pixels }
    let (all, isAnimation) := own.frames count
    let frames := all.map fun (c, p) => ({ picture? := p.map show_, milliseconds := least (timeOf c) } : Shown)
    { still := (frames.head?.bind (·.picture?)).getD (emptyOf own.header), frames, plays := if isAnimation then (if plays = 0 then none else some plays) else some 1 }

end Images.Png.Browser.Webkit
