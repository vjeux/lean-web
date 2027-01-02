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
/-- The pixels of some image data with the size in the header, not multiplied by alpha yet, and what there is of its lines. A frame is kept as rows of samples that are 0 at first, and without one for alpha such a pixel is black. -/
def kept (own : Opened) (h : Header) (run : Run) (isFrame : Bool := false) : Array UInt32 × Read :=
  let s := { own.said with header := h }
  let rows := Libpng.rows true run.chunks (sizesOf h)
  let read := Read.of h rows.data rows.given
  let count := if h.type = .truecolor || h.type = .truecolorWithAlpha then 3 else 1
  let significant := (s.significant.map fun b => (b.extract 0 count).toList.foldl (fun n v => max n v.toNat) 0).getD 0
  -- The reader of a frame gets it as it is in binary64 without what is behind the point, and what is 128 or more counts as it is, in 100,000ths (`convert_gamma_value`).
  let gamma := (own.together.gamma.map fun v => if isFrame then (0.00001 * v.toFloat * 100000).toUInt64.toNat else v).map fun v => if v < 12800000 then v else (v + 50000) / 100000
  let colors := Colors.of s (Libpng.tonesOf false gamma significant (h.bitDepth = 16)) true
  (paint h (colors.pixel read.lines) (if isFrame && !s.hasAlpha then 0xff000000 else 0) read.count, read)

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

/-- What there is of a file with an animation, chunk by chunk. -/
structure Store where
  /-- The static image, which lies in the place of the first frame, and whether there is a picture in this place: a row of the static one has come, or a later one has begun. -/
  static : Picture := { width := 0, height := 0, pixels := #[] }
  hasFirst : Bool := false
  /-- `m_hasInfo`: whether the image data have begun. -/
  hasInfo : Bool := false
  /-- `m_isAnimated`, and how many frames and plays the last right `acTL` says. -/
  isAnimated : Bool := false
  counts : Option (Nat × Nat) := none
  /-- `m_sequenceNumber` -/
  next : Nat := 0
  /-- `m_frameInfo`: whether data for a frame are taken, and `m_frameIsHidden`: whether the static image is no frame. -/
  hasControl : Bool := false
  isHidden : Bool := false
  /-- The last right `fcTL`, and the data behind it, if its frame has a reader of its own (`m_totalFrames`). -/
  control : Option fcTL := none
  run : Option Run := none
  /-- The frames that are through. -/
  frames : Array (fcTL × Picture) := #[]

/-- `fallbackNotAnimated` -/
def Store.fallen (own : Store) : Store := { own with isAnimated := false }

/-- How many frames there can be. -/
def Store.count (own : Store) : Nat := (own.counts.map (·.1)).getD 1

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L880-L1023
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L1060-L1077
/-- A frame is through (`processingFinish`, `frameComplete`): the static image, or the data of a later one as an image of their own, laid on the canvas that the one before leaves (`initFrameBuffer`, `paintFrame`). None where its reader finds an error. -/
def Store.finish (own : Store) (file : Opened) : Option Store := do
  let s := file.said
  if !own.hasInfo then return own
  let c := own.control.getD default
  let push (own : Store) (p : Picture) : Store := if own.isHidden || own.count ≤ own.frames.size then own else { own with frames := own.frames.push (c, p) }
  match own.run with
  | none => return push own own.static
  | some run =>
    let h := sizedAs s.header c
    let (pixels, read) := kept { file with said := { s with significant := none } } h run true
    guard (!read.isOdd && (Libpng.rows true run.chunks (sizesOf h)).isEnded)
    let own := { own with run := none }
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
    return push own p

/-- How the reading of a file ends: with its last chunk, with the file, or with an error, with which its decoder gives no frame at all. -/
inductive Ending where
  | done
  | cut
  | lost
deriving DecidableEq

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L653-L839
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L1025-L1084
/-- One chunk of the animation (`readChunks`, `processingStart`), in front of the image data or behind them. Nobody asks for its sum. None for an error that ends the file: a frame that lies on a static image without a row. -/
def Store.chunk (file : Opened) (own : Store) (c : Found) : Option Store :=
  let big (i : Nat) : Nat := Raster.bigEndian c.data i 4
  let h := file.header
  match nameOf c.type with
  | "acTL" =>
    if c.length ≠ 8 || own.hasInfo || own.isAnimated then some own
    else if big 0 = 0 || 2 ^ 18 ≤ big 0 || 2 ^ 31 ≤ big 4 then some own.fallen
    else some { own with counts := some (big 0, big 4), isAnimated := true, isHidden := own.isHidden || !own.hasControl }
  | "fcTL" =>
    if c.length ≠ 26 || own.hasInfo && !own.isAnimated then some own else
      match ({ own with hasControl := false }).finish file with
      | none => some { own with hasControl := false }.fallen
      | some own =>
        let isNext : Bool := big 0 = own.next
        let own := { own with next := own.next + 1 }
        match controlFrom c.data with
        | none => some own.fallen
        | some control =>
          if !isNext || h.width < control.x_offset + control.width || h.height < control.y_offset + control.height || 2 < control.dispose_op || 1 < control.blend_op then some own.fallen
          else
            let own := { own with control := some control, hasControl := true, isHidden := false }
            -- A reader of its own has no image without a pixel.
            some (if !own.hasInfo then own else if control.width = 0 || control.height = 0 then own.fallen else { own with run := some { next := 0 } })
  | "fdAT" =>
    if c.length < 4 || !own.hasControl || !own.isAnimated then some own
    else if big 0 ≠ own.next then some { own with next := own.next + 1 }.fallen
    else
      let own := { own with next := own.next + 1 }
      match own.run with
      -- Here the process for web content ends (`png/ending-webkit-data-behind-the-image`).
      | none => some own
      | some run =>
        if own.frames.size = 1 && 1 < own.count && !own.hasFirst then none
        else let data := c.data.extract 4 c.data.size; some { own with hasFirst := true, run := some { run with data := run.data ++ data, chunks := run.chunks ++ [data] } }
  | _ => some own

-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngpread.c#L167-L418
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngpread.c#L534-L572
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrutil.c#L2885-L3060
/-- The chunks behind the image data (`png_push_read_chunk`, `png_handle_unknown`). `isFirst` is for the one right behind them, whose type isn't looked at. -/
def Store.behind (file : Opened) (own : Store) (isFirst : Bool) : List Found → Store × Ending
  | [] => (own, .cut)
  | c :: more =>
    let name := nameOf c.type
    if 2 ^ 31 ≤ c.length || !isFirst && !Libpng.hasLetters c.type then (own, .lost)
    -- More image data behind something else begin the header anew, and that is an error.
    else if name = "IDAT" || name = "IHDR" && c.length ≠ 13 then (own, .lost)
    else if !c.isWhole then (own, .cut)
    else if name = "IHDR" || !c.isRight && isCritical c.type || name = "PLTE" && file.said.hasPalette then (own, .lost)
    else if name = "IEND" then (own, .done)
    else match own.chunk file c with
      | none => (own, .lost)
      | some own => own.behind file false more

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L573-L614
/-- The frames of a file with `acTL`, and what an element shows, which is the first one as it is when the reading ends (`pngComplete`). After an error `ImageDecoder` gives no frame, and an element what there is. -/
def Opened.frames (own : Opened) (start : Store) : List (fcTL × Option Picture) × Picture :=
  let h := own.header
  let run := own.run
  let (pixels, read) := kept own h run
  let static : Picture := { width := h.width, height := h.height, pixels := converted own.stored pixels }
  let start := { start with static, hasFirst := 0 < read.count, hasInfo := true }
  let (store, ending) :=
    if read.isOdd || run.broken.isSome && !run.isCut then (start, Ending.lost) else if run.isCut then (start, .cut)
    else if (Libpng.rows true run.chunks (sizesOf h)).isEnded then start.behind own true (own.chunks.toList.drop run.next) else (start, .lost)
  let store := if ending = .done && store.isAnimated then (store.finish own).getD store else store
  let first := (store.frames[0]?.map (·.2)).getD static
  let all := match ending with
    | .lost => [(store.control.getD default, none)]
    | .cut => store.frames.toList.map fun (c, p) => (c, some p)
    | .done => if store.frames.isEmpty then [(store.control.getD default, some static)] else store.frames.toList.map fun (c, p) => (c, some p)
  (if store.hasFirst then all else match all with | (c, _) :: more => (c, none) :: more | [] => [], first)

/-! ## A page -/

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/png/PNGImageDecoder.cpp#L244-L256
/-- What a page has of a file. An animation has fewer than 2¹⁸ frames. -/
def film? (data : ByteArray) : Option Film := (open? data).map fun own =>
  let start := own.front.foldl (fun store c => (store.chunk own c).getD store) ({} : Store)
  match start.counts with
  | none => { still := own.still }
  | some (_, plays) =>
    let show_ (p : Picture) : Picture := { p with pixels := converted raised p.pixels }
    let (all, still) := own.frames start
    let frames := all.map fun (c, p) => ({ picture? := p.map show_, milliseconds := least (timeOf c) } : Shown)
    { still := show_ still, frames, plays := if start.isAnimated then (if plays = 0 then none else some plays) else some 1 }

end Images.Png.Browser.Webkit
