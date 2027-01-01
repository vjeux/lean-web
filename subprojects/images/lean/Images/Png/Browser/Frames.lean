/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. What is for Chromium and for WebKit and what is from libpng is ported from other files, and is under the notices in `spec-data/png-crate/0.18.1/`, `spec-data/skia/m159/`, `spec-data/chromium/159.0.8154.112/`, `spec-data/webkit/2413/`, `spec-data/libpng/1.6.59/`
and `spec-data/libpng/1.6.40/`, which say what is from where. -/
import Images.Png.Browser.Shown

/-!
# What browsers make of animated PNG files (spec 066 FR9, FR15)

PNG 3 says what each frame is and what becomes of the one before it (§11.3.6), and that a decoder is to stop where something is wrong (§13.1). The three browsers differ in what they still show of a file that isn't as the text has it, and in the arithmetic by which a frame lies on another:

* Chromium 159.0.8154.112: `SkPngRustCodec.cpp` with the crate `png`, `SkCodec.cpp` and Blink's `skia_image_decoder_base.cc`. A frame whose data are wrong fails, and with it those that begin with what it shows;
* Firefox 162.0.2: libpng 1.6.59 with its changes for animations (`pngpread.c`, `pngrutil.c`), `nsPNGDecoder.cpp`, `Decoder.cpp`, `SurfaceFilters.h` and `imgFrame.cpp`. Whatever is wrong ends the animation with the frame before it;
* WebKit at 89ba57fa: `PNGImageDecoder.cpp`, which reads each frame as a file of its own with a second reader of libpng, and shows the static image when something is wrong.
-/

namespace Images.Png.Browser

open Images.Gen.Png
open Images.Bmp (Picture argb)

deriving instance Inhabited for fcTL

/-- A frame as a page that plays it gets it: all of the canvas, and how long it is shown, in milliseconds. -/
structure Shown where
  /-- None for a frame that fails. -/
  picture? : Option Picture
  milliseconds : Nat
deriving Inhabited

/-! ## A canvas -/

/-- A canvas with a rectangle of it changed: `f` gives a new pixel from the one of a picture and the one that is there. -/
def onto (canvas : Picture) (x y width height : Nat) (own : Array UInt32) (f : UInt32 → UInt32 → UInt32) : Picture :=
  let pixels := height.fold (init := canvas.pixels) fun j _ all => width.fold (init := all) fun i _ all =>
    let k := (y + j) * canvas.width + x + i
    all.set! k (f (own[j * width + i]?.getD 0) (all[k]?.getD 0))
  { canvas with pixels }

def clear (canvas : Picture) (c : fcTL) : Picture := onto canvas c.x_offset c.y_offset c.width c.height #[] fun _ _ => 0
def emptyOf (h : Header) : Picture := { width := h.width, height := h.height, pixels := .replicate (h.width * h.height) 0 }

/-- Whether the rectangle of one frame lies in that of another one. -/
def isInsideOf (a b : fcTL) : Bool :=
  b.x_offset ≤ a.x_offset && b.y_offset ≤ a.y_offset && a.x_offset + a.width ≤ b.x_offset + b.width && a.y_offset + a.height ≤ b.y_offset + b.height

/-- Whether a frame covers its image. -/
def isFull (h : Header) (c : fcTL) : Bool := c.width = h.width && c.height = h.height

/-- Two colors put together byte by byte. -/
def bytewise (f : UInt32 → UInt32 → UInt32) (a b : UInt32) : UInt32 :=
  let of (shift : UInt32) : UInt32 := (min 255 (f (a >>> shift &&& 255) (b >>> shift &&& 255))) <<< shift
  of 24 ||| of 16 ||| of 8 ||| of 0

/-- One color over another in the frames of Chromium's `ImageDecoder`, which aren't multiplied by alpha (`blendRow`): by Skia's pipeline in binary32, multiplied first and divided at the end. An element has the frames multiplied, which can be off by one. -/
def overPipeline (own below : UInt32) : UInt32 :=
  let of (c shift : UInt32) : Float32 := (c >>> shift &&& 255).toFloat32 * (1 / 255)
  let (sa, da) := (of own 24, of below 24)
  let a := Raster.Skia.Pipeline.mad da (1 - sa) sa
  let over := if a == 0 then 0 else 1 / a
  let channel (shift : UInt32) : UInt8 := Raster.Skia.Pipeline.toByte (Raster.Skia.Pipeline.mad (of below shift * da) (1 - sa) (of own shift * sa) * over)
  argb (Raster.Skia.Pipeline.toByte a) (channel 16) (channel 8) (channel 0)

/-- The same by Skia's routine for rows of pixels, which Firefox calls by itself and which approximates the quotient (`SkPMSrcOver`). -/
def overRow (own below : UInt32) : UInt32 :=
  let rest := (256 : UInt32) - own >>> 24
  bytewise (fun s d => s + d * rest / 256) own below

/-- One color over another in WebKit, where only the one below is multiplied by alpha (`blendPixel`). -/
def overStore (own below : UInt32) : UInt32 :=
  let a := own >>> 24
  if a = 0 then below else if a = 255 || below >>> 24 = 0 then floored own else
    let rest := 255 - a
    (a + rest * (below >>> 24) / 255) <<< 24 ||| bytewise (fun s d => (s * a + d * rest) / 255) (own &&& 0xffffff) (below &&& 0xffffff)

/-! ## The frames of a file -/

/-- A frame as its chunks have it. -/
structure Found.Frame where
  control : fcTL
  run : Run
  /-- The place of its data in the file, and where they end in each of its chunks. -/
  start : Nat := 0
  ends : List Nat := []
deriving Inhabited

/-- Where the compressed data of a run end in each of its chunks. -/
def endsOf (run : Run) : List Nat := (run.chunks.foldl (init := (([] : List Nat), 0)) fun (all, n) c => ((n + c.size) :: all, n + c.size)).1

/-- The place of the data of a chunk in the file. -/
def placeOf (chunks : Array Found) (i : Nat) : Nat := (List.range i).foldl (fun n k => n + 12 + (chunks[k]?.getD default).length) 16

/-- The header for the image of a frame. -/
def sizedAs (h : Header) (c : fcTL) : Header := { h with width := c.width, height := c.height }

/-! ## Chromium -/

/-- Chunks `fdAT` from one on, which have the numbers from `next` on. Behind them stands the number that comes next. -/
def dataRun (chunks : Array Found) : (fuel i next : Nat) → (out : Run) → Run × Nat
  | 0, _, next, out => (out, next)
  | fuel + 1, i, next, out => match chunks[i]? with
    | none => ({ out with isCut := true }, next)
    | some c =>
      if nameOf c.type ≠ "fdAT" then ({ out with next := i }, next) else
        let data := c.data.extract 4 c.data.size
        let own := { out with data := out.data ++ data, chunks := out.chunks ++ [data], next := i + 1 }
        if c.length < 4 || 4 ≤ c.data.size && Raster.bigEndian c.data 0 4 ≠ next then ({ out with broken := some out.data.size }, next)
        else if c.isRight then dataRun chunks fuel (i + 1) (next + 1) own
        else ({ own with broken := some own.data.size, isCut := !c.isWhole }, next)

/-- Whether the chunks of a run are right up to the next one behind them, so that the crate comes to the frame behind (`finish_decoding_image_data`). Nobody looks at the compressed data on this way. -/
def Run.isPassed (own : Run) : Bool := own.broken.isNone && !own.isCut

/-- The chunks between two frames (`read_until_image_data`), up to the image data of the next one. None for an error, or the end of the file. -/
def Crate.toNext (chunks : Array Found) : (fuel i : Nat) → (own : Crate) → (hasNew : Bool) → Option (Crate × Nat)
  | 0, _, _, _ => none
  | fuel + 1, i, own, hasNew => match chunks[i]? with
    | none => none
    | some c => match nameOf c.type with
      | "fdAT" => if hasNew && 4 ≤ c.length then some (own, i) else none
      | "IEND" | "IDAT" => none
      | name => do Crate.toNext chunks fuel (i + 1) (← own.chunk c) (hasNew || name = "fcTL")

/-- The frames that are found (`parseAdditionalFrameInfos`): each as soon as its chunk and the beginning of its data are there, and the chunks of the one before are right. -/
def moreFrames (chunks : Array Found) (count : Nat) : (fuel i : Nat) → (own : Crate) → (isPassed : Bool) → (out : List Found.Frame) → List Found.Frame
  | 0, _, _, _, out => out.reverse
  | fuel + 1, i, own, isPassed, out =>
    if count ≤ out.length || !isPassed then out.reverse else match Crate.toNext chunks chunks.size i own false with
      | none => out.reverse
      | some (own, k) =>
        let (run, next) := dataRun chunks chunks.size k own.next { next := k }
        let frame : Found.Frame := { control := own.said.first.getD default, run, start := placeOf chunks k + 4, ends := endsOf run }
        moreFrames chunks count fuel run.next { own with next } run.isPassed (frame :: out)

/-- `SkFrameHolder::setAlphaAndRequiredFrame`: the frame whose canvas each one begins with, none for an empty one. `hasAlpha` is whether the file can have transparent pixels. -/
def requiredFrames (h : Header) (hasAlpha : Bool) (all : Array fcTL) : Array (Option Nat) := Id.run do
  -- For Skia nothing lies in anything.
  let inside (a b : fcTL) : Bool := a.width ≠ 0 && a.height ≠ 0 && isInsideOf a b
  let mut out : Array (Option Nat) := #[]
  for i in [0:all.size] do
    let c := all[i]?.getD default
    let isOver := hasAlpha && c.blend_op = 1
    -- The last one before it that stays.
    let before := (List.range i).reverse.find? fun k => (all[k]?.getD default).dispose_op ≠ 2
    let need : Option Nat := do
      if !isOver && isFull h c then none
      let k ← before
      let p := all[k]?.getD default
      if p.dispose_op = 1 && (isFull h p || (out[k]?.join).isNone) then none
      if isOver then return k
      -- Those that this one covers don't matter.
      (List.range i).foldlM (init := k) fun k _ => if inside (all[k]?.getD default) c then out[k]?.join else some k
    out := out.push need
  return out

/-- All frames of a file with `acTL` in Chromium, and what an element has of the first one, which are the rows that came. One that fails has no picture, as little as those that need it. -/
def Opened.inChromium (own : Opened) (crate : Crate) (count : Nat) : List (fcTL × Option Picture) × Picture :=
  let s := own.said
  let h := s.header
  let run := imageRun own.chunks own.chunks.size own.first { next := own.first }
  -- Image data that no frame has are passed over.
  let first? : Option Found.Frame := s.first.map fun control => { control, run, start := own.start, ends := endsOf run }
  let all := moreFrames own.chunks count (count + 1) run.next { crate with isBehind := true } run.isPassed first?.toList
  let needs := requiredFrames h s.hasAlpha (all.map (·.control)).toArray
  -- Rows of a pass fill those around them only where the rows of the frame are whole ones of the canvas (`expandDecodedInterlacedRow`).
  let read (one : Found.Frame) : Kept :=
    let c := one.control
    kept .chromium own (sizedAs h c) one.run one.start one.ends true (c.x_offset = 0 || c.y_offset + c.height < h.height)
  let frames := (all.zipIdx.foldl (init := (#[] : Array (fcTL × Option Picture))) fun done (one, i) =>
    let c := one.control
    let ground? : Option Picture := match (needs[i]?).join with
      | none => some (emptyOf h)
      | some k => (done[k]?.bind (·.2)).map fun p => let before := (done[k]?.getD default).1; if before.dispose_op = 1 then clear p before else p
    let own? : Option Picture := do
      let ground ← ground?
      let image := read one
      guard image.isWhole
      return onto ground c.x_offset c.y_offset c.width c.height image.pixels (if i ≠ 0 && c.blend_op = 1 && s.hasAlpha then overPipeline else fun own _ => own)
    done.push (c, own?)).toList
  let still := (frames.head?.bind (·.2)).getD ((all.head?.map fun one => let c := one.control; onto (emptyOf h) c.x_offset c.y_offset c.width c.height (read one).pixels fun own _ => own).getD (emptyOf h))
  (frames, still)

/-! ## Firefox -/

/-- What libpng says of a later frame's chunk (`png_handle_fcTL`, `png_ensure_fcTL_is_valid`). None for an error. -/
def controlOf (h : Header) (next : Nat) (c : Found) : Option fcTL := do
  guard (c.length = 26)
  let control ← controlFrom c.data
  guard (control.sequence_number = next && isInside h control && control.dispose_op ≤ 2 && control.blend_op ≤ 1)
  return control

/-- The chunks of a later frame (`png_push_read_IDAT`): its `fdAT`s, and what else stands between them while its compressed data have no end, which is passed over. Behind them stands the number that comes next, and what ends the file: an error, and whether what came before is kept with it
(`mErrorIsRecoverable`: a wrong sum, or a type that isn't one). -/
def laterRun (chunks : Array Found) (sizes : List (Nat × Nat)) : (fuel i next : Nat) → (out : Run) → Run × Nat × Option Bool
  | 0, _, next, out => (out, next, some true)
  | fuel + 1, i, next, out => match chunks[i]? with
    | none => ({ out with isCut := true }, next, some true)
    | some c =>
      if nameOf c.type = "fdAT" then
        if c.length < 4 || 4 ≤ c.data.size && Raster.bigEndian c.data 0 4 ≠ next then (out, next, some false) else
          let data := c.data.extract 4 c.data.size
          let own := { out with data := out.data ++ data, chunks := out.chunks ++ [data], next := i + 1 }
          if c.isRight then laterRun chunks sizes fuel (i + 1) (next + 1) own else ({ own with isCut := !c.isWhole }, next, some true)
      else if (Libpng.rows false out.chunks sizes).isEnded then ({ out with next := i }, next, none)
      else if nameOf c.type = "IEND" then (out, next, some false)
      else if !c.isWhole || !c.isRight && isCritical c.type then ({ out with isCut := !c.isWhole }, next, some true)
      else laterRun chunks sizes fuel (i + 1) next out

/-- The frames from a chunk on, up to the one with the number `count` of the file (`png_push_read_chunk`). `done` is how many there were, and `hasControl` whether the chunk of the next one was there. The last one isn't kept where an error ends it that isn't forgiven. -/
def framesIn (h : Header) (chunks : Array Found) (count : Nat) : (fuel i next done : Nat) → (control : Option fcTL) → (out : List Found.Frame) → List Found.Frame
  | 0, _, _, _, _, out => out.reverse
  | fuel + 1, i, next, done, control, out =>
    if count ≤ done then out.reverse else match chunks[i]? with
      | none => out.reverse
      | some c =>
        let pass (_ : Unit) : List Found.Frame := if !c.isWhole || !c.isRight && isCritical c.type then out.reverse else framesIn h chunks count fuel (i + 1) next done control out
        match nameOf c.type, control with
        | "IDAT", control => if control.isSome || 1 < done then out.reverse else pass ()
        | "fdAT", none => if done < 2 || !c.isRight || c.length < 4 || Raster.bigEndian c.data 0 4 ≠ next then out.reverse else framesIn h chunks count fuel (i + 1) (next + 1) done control out
        | "fdAT", some control =>
          let (run, next, error?) := laterRun chunks (sizesOf (sizedAs h control)) chunks.size i next { next := i }
          let frame : Found.Frame := { control, run }
          match error? with
          | none => framesIn h chunks count fuel run.next next (done + 1) none (frame :: out)
          | some isKept => (if isKept then frame :: out else out).reverse
        | "fcTL", _ => match if c.isRight then controlOf h next c else none with
          | none => out.reverse
          | some own => framesIn h chunks count fuel (i + 1) (next + 1) done (some own) out
        | "IEND", _ => out.reverse
        | _, _ => pass ()

/-- The numbers of the first frame's chunk in Firefox: one of another size than the image counts for nothing, and the image data are no frame then. -/
def firstControl? (h : Header) (front : List Found) : Option (Option fcTL × Nat) :=
  front.foldlM (init := ((none : Option fcTL), 0)) fun (own, next) c =>
    if nameOf c.type ≠ "fcTL" then some (own, next)
    else if c.length < 4 || Raster.bigEndian c.data 0 4 ≠ next then none
    else match controlFrom c.data with
      | some control =>
        if own.isSome || c.length ≠ 26 || control.x_offset ≠ 0 || control.y_offset ≠ 0 || control.width ≠ h.width || control.height ≠ h.height then some (own, next + 1)
        else if control.dispose_op ≤ 2 && control.blend_op ≤ 1 then some (some control, next + 1) else none
      | none => some (own, next + 1)

/-- A new picture of Firefox's before any row has come: white where it can't let anything through, which is one without alpha that covers everything, and clear else. -/
def blankOf (h : Header) (c : fcTL) (hasAlpha : Bool) : Picture := { emptyOf h with pixels := .replicate (h.width * h.height) (if isFull h c && !hasAlpha then 0xffffffff else 0) }

/-- A frame by itself, as an element has the first one: the rows that came, in their place. -/
def alone (h : Header) (c : fcTL) (hasAlpha : Bool) (image : Kept) : Picture :=
  onto (blankOf h c hasAlpha) c.x_offset c.y_offset c.width (if image.isFirstPass then min c.height image.next else c.height) image.pixels fun own _ => own

/-- A frame laid on the canvas that the one before it leaves (`BlendAnimationFilter`), row by row as they come. Every pass of an interlaced one begins with the topmost row again, and a row takes the canvas as soon as the one before it is through. Those behind it keep what the pass
before has made of them, and in the first pass they are what a new picture has. `before?` is the canvas that is there, with what made it. -/
def onCanvas (h : Header) (c : fcTL) (hasAlpha : Bool) (before? : Option (fcTL × Picture)) (image : Kept) : Picture :=
  -- For libpng every frame without alpha replaces what is there (`png_set_next_frame_fcTL`).
  let isOver := c.blend_op = 1 && hasAlpha
  let (ground, below) := match before? with
    | none => (emptyOf h, emptyOf h)
    | some (before, p) =>
      if before.dispose_op ≠ 1 then (p, p) else
        -- What the new frame replaces anyway isn't made clear first.
        let ground := clear p before
        (ground, if isInsideOf before c && !isOver then p else ground)
  let laid := onto ground c.x_offset c.y_offset c.width c.height image.pixels (if isOver && before?.isSome then overRow else fun own _ => own)
  if c.height ≤ image.next then laid else
    let edge := c.y_offset + image.next
    -- One that covers everything and replaces it doesn't ask for the canvas.
    let laid := onto laid 0 edge h.width 1 (if isFull h c && !isOver then #[] else below.pixels.extract (edge * h.width) ((edge + 1) * h.width)) fun own _ => own
    if image.isFirstPass then onto laid 0 (edge + 1) h.width (h.height - edge - 1) (blankOf h c hasAlpha).pixels fun own _ => own else laid

/-- The frames of a file with `acTL` in Firefox, and what an element has of the first one, which it gets by itself (`FIRST_FRAME_ONLY`). A frame lies on the last one before it that isn't taken back (`mRestoreFrame`), and what isn't opaque anywhere replaces what is below it. -/
def Opened.inFirefox (own : Opened) (count : Nat) : List (fcTL × Option Picture) × Picture := (firstControl? own.said.header (own.chunks.toList.take own.first)).elim ([], emptyOf own.said.header) fun (first?, next) =>
  let s := own.said
  let h := s.header
  let run := imageRun own.chunks own.chunks.size own.first { next := own.first }
  let isThrough := run.broken.isNone && !run.isCut && (Libpng.rows false run.chunks (sizesOf h)).isEnded && !(first?.isNone && (kept .firefox own h run 0 []).isOdd)
  let isKept := isThrough || run.broken.isSome || run.isCut
  let more := if isThrough then framesIn h own.chunks (if first?.isSome then count else count + 1) own.chunks.size run.next next 1 none [] else []
  let first : List Found.Frame := match first? with | some control => if isKept then [{ control, run }] else [] | none => []
  let go := (first ++ more).foldl (init := (([] : List (fcTL × Option Picture)), (none : Option (fcTL × Picture)), true)) fun (out, base?, isOpen) one =>
    if !isOpen then (out, base?, isOpen) else
      let c := one.control
      let image := kept .firefox own (sizedAs h c) one.run 0 [] (!out.isEmpty)
      if image.isOdd then (out, base?, false) else
        let p := onCanvas h c s.hasAlpha base? image
        ((c, some p) :: out, if c.dispose_op = 2 then base? else some (c, p), true)
  let still := match first ++ more with
    | [] => emptyOf h
    | one :: _ => let image := kept .firefox own (sizedAs h one.control) one.run 0 [] false; if image.isOdd then emptyOf h else alone h one.control s.hasAlpha image
  (go.1.reverse, still)

/-! ## WebKit -/

/-- What WebKit has of a file with an animation: the canvas of each frame, or the one that is left when something is wrong (`fallbackNotAnimated`). -/
structure Store where
  frames : Array (fcTL × Picture) := #[]
  /-- The static image, which lies in the place of the first frame. -/
  static : Picture
  isLost : Bool := false
  next : Nat := 0
  control : Option fcTL := none
  run : Run := { next := 0 }

/-- A frame is through (`processingFinish`): its data as an image of their own, laid on the canvas that the one before leaves (`initFrameBuffer`, `paintFrame`). -/
def Store.finish (own : Store) (file : Opened) (count : Nat) : Store := match own.control with
  | none => own
  | some c =>
    let s := file.said
    let h := sizedAs s.header c
    let own := { own with control := none }
    let image := kept .webkit { file with said := { s with significant := none } } h own.run 0 [] true
    if image.isOdd || !(Libpng.rows true own.run.chunks (sizesOf h)).isEnded then { own with isLost := true }
    else if count ≤ own.frames.size then own
    else
      let before := own.frames.toList.zipIdx.reverse.find? fun ((c, _), i) => i = 0 || c.dispose_op ≠ 2
      let ground := match before with
        | none => own.static
        | some ((c, p), i) => if c.dispose_op = 0 then p else if i = 0 || isFull s.header c then emptyOf s.header else clear p c
      let p := onto ground c.x_offset c.y_offset c.width c.height image.pixels (if c.blend_op = 1 && s.hasAlpha then overStore else fun own _ => floored own)
      -- All of the rectangle is changed then, also where the frame has left what was there.
      let p := match file.change with
        | .lcms change =>
          let part := (Array.range (c.width * c.height)).map fun i => p.pixels[(c.y_offset + i / c.width) * p.width + c.x_offset + i % c.width]?.getD 0
          onto p c.x_offset c.y_offset c.width c.height (converted change part) fun own _ => own
        | _ => p
      { own with frames := own.frames.push (c, p) }

/-- One chunk behind the image data (`readChunks`). -/
def Store.chunk (file : Opened) (count : Nat) (own : Store) (c : Found) : Store :=
  if own.isLost || !c.isRight then own else match nameOf c.type with
  | "fcTL" =>
    if c.length ≠ 26 then own else
      let own := own.finish file count
      let s := file.said
      match controlFrom c.data with
      | some control =>
        if own.isLost || control.sequence_number ≠ own.next || control.width = 0 || control.height = 0 || s.header.width < control.x_offset + control.width || s.header.height < control.y_offset + control.height || 2 < control.dispose_op || 1 < control.blend_op then { own with isLost := true }
        else { own with next := own.next + 1, control := some control, run := { next := 0 } }
      | none => own
  | "fdAT" =>
    if c.length < 4 || own.control.isNone then own
    else if Raster.bigEndian c.data 0 4 ≠ own.next then { own with isLost := true }
    else let data := c.data.extract 4 c.data.size; { own with next := own.next + 1, run := { own.run with data := own.run.data ++ data, chunks := own.run.chunks ++ [data] } }
  | _ => own

/-- The frames of a file with `acTL` in WebKit, and whether they are an animation. -/
def Opened.inWebkit (own : Opened) (count : Nat) : List (fcTL × Option Picture) × Bool :=
  let s := own.said
  let h := s.header
  let run := imageRun own.chunks own.chunks.size own.first { next := own.first }
  let image := kept .webkit own h run 0 []
  let static : Picture := { width := h.width, height := h.height, pixels := converted own.stored image.pixels }
  -- The first frame's chunk is looked at as the others are, but for its size.
  let front := (own.chunks.toList.take own.first).filter fun c => nameOf c.type = "fcTL" && c.length = 26 && c.isRight
  let start : Store := front.foldl (init := { static, isLost := image.isOdd }) fun store c => match controlFrom c.data with
    | some control => if store.isLost || control.sequence_number ≠ store.next || h.width < control.x_offset + control.width || h.height < control.y_offset + control.height || 2 < control.dispose_op || 1 < control.blend_op then { store with isLost := true } else { store with next := store.next + 1, frames := #[(control, static)] }
    | none => store
  let behind := own.chunks.toList.drop run.next
  let store := behind.foldl (Store.chunk own count) start
  let store := if behind.any (nameOf ·.type = "IEND") then store.finish own count else store
  if store.isLost || store.frames.size ≠ count then ([((store.frames[0]?.map (·.1)).getD default, some ((store.frames[0]?.map (·.2)).getD static))], false)
  else (store.frames.toList.map fun (c, p) => (c, some p), true)

/-! ## A page -/

/-- What a chunk `acTL` says: how many frames, and how often they are played, 0 for without end. -/
def countsOf (profile : Profile) (c : Found) : Option (Nat × Nat) := do
  guard (nameOf c.type = "acTL" && c.length = 8 && c.isRight)
  let (count, plays) := (Raster.bigEndian c.data 0 4, Raster.bigEndian c.data 4 4)
  guard (count ≠ 0 && count < 2 ^ 31 && plays < 2 ^ 31 && (profile ≠ .webkit || count < 2 ^ 18))
  return (count, plays)

/-- What a page has of a file: a picture, which is what an element gives a canvas, and for an animation its frames, each with how long it is shown in milliseconds, and how often they are played, none for without end. -/
structure Film where
  still : Picture
  frames : List Shown := []
  plays : Option Nat := some 1

def Profile.film? (profile : Profile) (data : ByteArray) : Option Film :=
  match open_ profile data with
  | .error .refused => none
  | .error (.empty width height) => some { still := { width, height, pixels := .replicate (width * height) 0 } }
  | .ok own =>
    let still (_ : Unit) : Option Film := some { still := own.still profile }
    let front := own.chunks.toList.take own.first
    let counts : Option (Nat × Nat) := if profile = .chromium then own.said.animation else (front.find? fun c => (countsOf profile c).isSome).bind (countsOf profile)
    match counts with
    | none => still ()
    | some (count, plays) =>
      -- Chromium changes the colors when it draws a frame.
      let seen : UInt32 → UInt32 := match profile, own.change with
        | .chromium, .blink _ _ (some (isMultiplied, draw)) _ => fun c => raised (draw (if isMultiplied then multiplied c else c))
        | .chromium, _ => fun c => raised (multiplied c)
        | _, _ => profile.seen
      let show_ (p : Picture) : Picture := { p with pixels := converted seen p.pixels }
      let see (least : Nat) (c : fcTL) (p : Option Picture) : Shown :=
        let time := if c.delay_den = 0 then 10 * c.delay_num else 1000 * c.delay_num / c.delay_den
        { picture? := p.map show_, milliseconds := if time < least then 100 else time }
      let plays := if plays = 0 then none else some plays
      match profile with
      | .chromium => match (front.drop 1).foldlM (init := ({ said := { header := own.said.header } } : Crate)) Crate.chunk with
        | none => still ()
        | some crate => let (all, still) := own.inChromium crate count; some { still := show_ still, frames := all.map fun (c, p) => see 0 c p, plays := if count = 1 then some 1 else plays }
      -- No frame is shown for less time than that.
      | .firefox => let (all, still) := own.inFirefox count; some { still := show_ still, frames := all.map fun (c, p) => see 11 c p, plays }
      | .webkit =>
        let (all, isAnimation) := own.inWebkit count
        let frames := all.map fun (c, p) => see 11 c p
        some { still := (frames.head?.bind (·.picture?)).getD (emptyOf own.said.header), frames := frames, plays := if isAnimation then plays else some 1 }

end Images.Png.Browser
