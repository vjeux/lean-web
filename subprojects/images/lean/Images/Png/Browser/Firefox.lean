/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. What is from Skia and from libpng is under their licenses, which are in `spec-data/skia/m159/LICENSE.md` and `spec-data/libpng/1.6.59/LICENSE.md`. -/
import Images.Browser.Firefox
import Images.Exif
import Images.Png.Browser.Gamma
import Images.Png.Browser.Libpng

/-!
# What Firefox makes of a PNG file (spec 066 FR9, FR12, FR13, FR15)

Firefox 162.0.2 has `nsPNGDecoder.cpp` around libpng 1.6.59, whose changes for animations (`pngpread.c`, `pngrutil.c`) give it the frames, and behind it `Decoder.cpp`, `SurfaceFilters.h` and `imgFrame.cpp`. Whatever is wrong ends an animation with the frame before it.
-/

namespace Images.Png.Browser.Firefox

open Images.Gen.Png
open Images.Bmp (Picture argb)
open Images.Browser
open Images.Browser.Firefox (Change divided)

/-! ## Files -/

/-- A file up to its image data. -/
structure Opened extends Begun where
  said : Said
  /-- What becomes of its colors; none where nothing does, and then libpng corrects the gamma. -/
  change? : Option Change

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L459-L566
/-- What a file says of its colors: from `cICP` on over `iCCP` to `gAMA` with `cHRM` ("the precedence order", PNG 3 §4.3), each passed over where it is missing or can't be used. -/
def changeOf? (s : Said) : Option Change :=
  let code (i : Nat) : Nat := ((s.codes.map fun b => byteAt b i).getD 0)
  let isGray := s.header.type = .greyscale || s.header.type = .greyscaleWithAlpha
  let ofCodes? : Option Raster.Qcms.Profile := if s.codes.isSome && code 2 = 0 && code 3 ≤ 1 then Raster.Qcms.Profile.ofCodes? (code 0) (if [1, 6, 14, 15].contains (code 1) then 13 else code 1) else none
  let ofFile? := (s.profile?.bind Raster.Qcms.Profile.read?).filter fun p => p.space = Raster.Icc.code "RGB " || isGray && p.space = Raster.Icc.code "GRAY"
  let ofNumbers? : Option Raster.Qcms.Profile := if s.isSrgb then none else do
    let points ← s.points
    let gamma ← s.gamma
    let signed (v : Nat) : Int := if v < 2 ^ 31 then v else (v : Int) - 2 ^ 32
    let xy := [2, 3, 4, 5, 6, 7, 0, 1].toArray.map fun i => 0.00001 * Float.ofInt (signed (points.getD i 0))
    Raster.Qcms.Profile.ofPoints? xy (.ofGamma (Raster.narrow (1 / (if gamma = 0 then 0 else 0.00001 * gamma.toFloat))))
  (ofCodes? <|> ofFile? <|> ofNumbers?).bind Change.of?

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L568-L826
/-- A file, if it is one here. -/
def open? (data : ByteArray) : Option Opened := do
  let own ← begun? data
  let h := own.header
  let said ← own.front.foldlM (init := ({ header := h } : Said)) fun s c => Libpng.chunk s true c
  guard (!(h.type = .indexedColor && said.palette.isNone) && h.width * h.height < 2 ^ 29)
  return { own with said, change? := changeOf? said }

/-! ## Interlaced images -/

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/SurfaceFilters.h#L1359-L1362
/-- A color between two others, `k` of `n` parts from the first: each of its bytes without what is behind the point (`InterpolateByte`). -/
def between (a b : UInt32) (k n : Nat) : UInt32 :=
  let of (shift : UInt32) : UInt32 := ((((a >>> shift) &&& 255).toNat * (n - k) + ((b >>> shift) &&& 255).toNat * k) / n).toUInt32 <<< shift
  of 0 ||| of 8 ||| of 16 ||| of 24

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L3415-L3895
/-- The rows of a pass as Firefox has them: every pixel that a row of the pass has gets its final color, and the others keep what they had. `all` is the image before it. -/
def combined (h : Header) (one : Lines) (pixel : Nat → Nat → UInt32) (start count : Nat) (all : Array UInt32) : Array UInt32 :=
  let p := one.pass
  count.fold (init := all) fun y _ all => one.pixels.fold (init := all) fun x _ all =>
    -- A pixel of an early pass is there for all those around it that only later passes have.
    let (left, top) := (p.column + x * p.columnStep, p.row + y * p.rowStep)
    let c := pixel (start + y * one.bytes) x
    (min (p.rowStep - p.row) (h.height - top)).fold (init := all) fun j _ all => (min (p.columnStep - p.column) (h.width - left)).fold (init := all) fun i _ all => all.set! ((top + j) * h.width + left + i) c

/-- How many rows `ADAM7InterpolatingFilter` has given on in its pass `pass` when it has got `count`: those up to the last one that the pass has, and all where no more of these come. -/
def givenOn (height pass count : Nat) : Nat :=
  let down := 2 ^ (3 - (pass - 1) / 2)
  let last := (count - 1) / down * down
  if count = 0 then 0 else if 7 ≤ pass then count else if last = (height - 1) / down * down then height else last + 1

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/SurfaceFilters.h#L1139-L1448
/-- `ADAM7InterpolatingFilter` in its pass `pass`, 1 to 7, on the first `count` rows of a picture: in every so many rows it takes every so many pixels as final ones, which are those that this pass and the ones before it have, and makes the others from them, across and then down.
`below` is what was there before. -/
def filtered (width height pass count : Nat) (all below : Array UInt32) : Array UInt32 :=
  let down := 2 ^ (3 - (pass - 1) / 2)
  let across := 2 ^ (3 - pass / 2)
  if count = 0 then below
  else if 7 ≤ pass then all.extract 0 (count * width) ++ below.extract (count * width) below.size
  else
    let last := (count - 1) / down * down
    let end_ := givenOn height pass count
    let row (y : Nat) : Array UInt32 := Array.ofFn fun x : Fin width =>
      let a := x.val / across * across
      let c := all[y * width + a]?.getD 0
      if x.val = a || width ≤ a + across then c else between c (all[y * width + a + across]?.getD 0) (x.val - a) across
    let rows := (Array.range (last / down + 1)).map fun k => row (k * down)
    end_.fold (init := below) fun y _ out =>
      let a := rows.getD (y / down) #[]
      let b := rows.getD (y / down + 1) a
      width.fold (init := out) fun x _ out => out.set! (y * width + x) (if y % down = 0 || last < y then a.getD x 0 else between (a.getD x 0) (b.getD x 0) (y % down) down)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L838-L935
/-- What Firefox shows of an interlaced image that is cut, with `unseen` where no row has come to.
 libpng gives every row of the image in each pass, those that the pass doesn't have as they were, and the filter is put on them. But each filter that stands in front of it sets it to its first row once more when the pipe is made
(`ResetToFirstRow` in `ConfigureFilter`), and the filter takes that for the next pass: it is `ahead` passes further than libpng. Behind the pixels stands the row that comes next. -/
def interpolated (h : Header) (pixel : Nat → Nat → UInt32) (ground unseen : UInt32) (done ahead : Nat) : Array UInt32 × Nat :=
  let (w, tall) := (h.width, h.height)
  let empty : Array UInt32 := .replicate (w * tall) ground
  -- libpng passes over those without a column.
  let passes := (h.passes.zip (List.range 7)).filter fun (p, _) => 0 < p.width w
  let go := passes.foldl (init := ((.replicate (w * tall) unseen, 0), empty, 0, done, true)) fun ((shown, next), own, start, left, isOpen) (p, k) =>
    if !isOpen then ((shown, next), own, start, left, isOpen) else
      let one : Lines := { pass := p, rows := (h.reduced p).rows, pixels := p.width w, bytes := (h.reduced p).rowBytes }
      let here := min left one.rows
      let own := combined h one pixel start here own
      let count := if here = one.rows then tall else min tall (p.row + here * p.rowStep)
      let pass := min 7 (k + 1 + ahead)
      ((filtered w tall pass count own shown, if count = 0 then next else givenOn tall pass count), own, start + one.rows * one.bytes, left - here, here = one.rows)
  go.1

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngpread.c#L767-L1039
/-- The row that comes next after so many lines, and whether the first pass isn't through. libpng gives every row of the image in each pass, and those above the first one that the pass has as soon as the pass before is through. -/
def nextRow (h : Header) (done : Nat) : Nat × Bool :=
  let go := (h.passes.filter fun p => 0 < p.width h.width).foldl (init := (h.height, done, true, true)) fun (next, left, isFirst, isOpen) p =>
    if !isOpen then (next, left, isFirst, isOpen) else
      let rows := (h.reduced p).rows
      let given := min h.height (p.row + min left rows * p.rowStep)
      if rows ≤ left then (h.height, left - rows, false, true) else (if given = 0 && !isFirst then h.height else given, 0, isFirst, false)
  (go.1, go.2.2.1)

/-! ## Pictures -/

/-- Some image data, read. -/
structure Kept where
  isWhole : Bool
  /-- Whether a line has a filter that isn't one. -/
  isOdd : Bool
  /-- The row that comes next, which is the height where all rows of a pass came, and whether that is the first pass: then nothing was ever in the rows below. -/
  next : Nat
  isFirstPass : Bool
  /-- Multiplied by alpha, where the file can have any. -/
  pixels : Array UInt32

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L172-L297
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L838-L935
/-- The pixels of some image data with the size in the header. `isFrame` is for one that isn't the first thing that a page sees of a file, so that it isn't shown before it is whole. -/
def kept (own : Opened) (h : Header) (run : Run) (isFrame : Bool := false) : Kept :=
  let s := { own.said with header := h }
  let rows := Libpng.rows false run.chunks (sizesOf h)
  let read := Read.of h rows.data rows.given
  -- One that is too small or too large is not corrected, and none where qcms does it.
  let gamma := if own.change?.isNone then s.gamma.filter fun v => 1000 ≤ v && v ≤ 10000000 else none
  let colors := Colors.of s (Libpng.tonesOf true gamma 0 (h.bitDepth = 16)) true
  let pixel : Nat → Nat → UInt32 := colors.pixel read.lines
  let (next, isFirstPass) := nextRow h read.count
  -- Rows that never came are white in a picture without alpha, and no color module sees them.
  let ground : UInt32 := if s.hasAlpha then 0 else 0xffffffff
  let multiply : UInt32 → UInt32 := if s.hasAlpha then multiplied else id
  let isGrayFirst := own.change?.any (·.isGray)
  let seen : UInt32 → UInt32 := match own.change? with | some c => fun v => multiply (c.change v) | none => multiply
  let change (all : Array UInt32) : Array UInt32 := converted (fun c => if c >>> 24 = 0 then ground else seen c) all
  let (pixels, next) :=
    if read.isWhole || isFrame || !h.interlaced then (change (paint h pixel 0 read.count), next)
    -- The colors are interpolated as they stand there: behind what changes them and multiplied by alpha, where a picture has one, and before that otherwise, but for a profile for gray.
    else if s.hasAlpha then interpolated h (fun start k => seen (pixel start k)) ground ground read.count (if own.change?.isSome && !isGrayFirst then 2 else 1)
    else if isGrayFirst then interpolated h (fun start k => seen (pixel start k)) ground ground read.count 0
    else let (all, next) := interpolated h pixel ground 0 read.count 1; (change all, next)
  { isWhole := read.isWhole, isOdd := read.isOdd, next, isFirstPass, pixels }

/-- What its `eXIf` says to a page: the way up, and the size of an element by the resolution. -/
def Opened.exif (own : Opened) : Images.Exif.Said := match own.said.exif with
  | some data => Images.Exif.inFirefox data own.header.width own.header.height
  | none => {}

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L1080-L1098
/-- The static image. An error that isn't a wrong sum takes the whole picture with it: too few compressed data with a chunk behind them, and a filter that isn't one. -/
def Opened.still (own : Opened) : Picture :=
  let h := own.header
  let run := own.run
  let image := kept own h run
  let isLost := image.isOdd || run.broken.isNone && !run.isCut && !(Libpng.rows false run.chunks (sizesOf h)).isEnded
  let pixels := if isLost then .replicate (h.width * h.height) 0 else if own.said.hasAlpha then converted divided image.pixels else image.pixels
  turned own.exif.way { width := h.width, height := h.height, pixels }

/-! ## Frames -/

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L2770-L2849
/-- What libpng says of a later frame's chunk (`png_handle_fcTL`, `png_ensure_fcTL_is_valid`). None for an error. -/
def controlOf (h : Header) (next : Nat) (c : Found) : Option fcTL := do
  guard (c.length = 26)
  let control ← controlFrom c.data
  guard (control.sequence_number = next && isInside h control && control.dispose_op ≤ 2 && control.blend_op ≤ 1)
  return control

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngpread.c#L505-L642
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

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngpread.c#L181-L389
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

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/opts/SkBlitRow_opts.h#L74-L88
/-- The same by Skia's routine for rows of pixels, which Firefox calls by itself and which approximates the quotient (`SkPMSrcOver`). -/
def overRow (own below : UInt32) : UInt32 :=
  let rest := (256 : UInt32) - own >>> 24
  bytewise (fun s d => s + d * rest / 256) own below

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L568-L826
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

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/imgFrame.cpp#L97-L117
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/imgFrame.cpp#L139-L220
/-- A new picture of Firefox's before any row has come: white where it can't let anything through, which is one without alpha that covers everything, and clear else. -/
def blankOf (h : Header) (c : fcTL) (hasAlpha : Bool) : Picture := { emptyOf h with pixels := .replicate (h.width * h.height) (if isFull h c && !hasAlpha then 0xffffffff else 0) }

/-- A frame by itself, as an element has the first one: the rows that came, in their place. -/
def alone (h : Header) (c : fcTL) (hasAlpha : Bool) (image : Kept) : Picture :=
  onto (blankOf h c hasAlpha) c.x_offset c.y_offset c.width (if image.isFirstPass then min c.height image.next else c.height) image.pixels fun own _ => own

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/SurfaceFilters.h#L490-L888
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

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L1000-L1078
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/Decoder.cpp#L338-L429
/-- The frames of a file with `acTL`, and what an element has of the first one, which it gets by itself (`FIRST_FRAME_ONLY`). A frame lies on the last one before it that isn't taken back (`mRestoreFrame`), and what isn't opaque anywhere replaces what is below it. -/
def Opened.frames (own : Opened) (count : Nat) : List (fcTL × Option Picture) × Picture := (firstControl? own.header own.front).elim ([], emptyOf own.header) fun (first?, next) =>
  let s := own.said
  let h := own.header
  let run := own.run
  let isThrough := run.broken.isNone && !run.isCut && (Libpng.rows false run.chunks (sizesOf h)).isEnded && !(first?.isNone && (kept own h run).isOdd)
  let isKept := isThrough || run.broken.isSome || run.isCut
  let more := if isThrough then framesIn h own.chunks (if first?.isSome then count else count + 1) own.chunks.size run.next next 1 none [] else []
  let first : List Found.Frame := match first? with | some control => if isKept then [{ control, run }] else [] | none => []
  let go := (first ++ more).foldl (init := (([] : List (fcTL × Option Picture)), (none : Option (fcTL × Picture)), true)) fun (out, base?, isOpen) one =>
    if !isOpen then (out, base?, isOpen) else
      let c := one.control
      let image := kept own (sizedAs h c) one.run (!out.isEmpty)
      if image.isOdd then (out, base?, false) else
        let p := onCanvas h c s.hasAlpha base? image
        ((c, some p) :: out, if c.dispose_op = 2 then base? else some (c, p), true)
  let still := match first ++ more with
    | [] => emptyOf h
    | one :: _ => let image := kept own (sizedAs h one.control) one.run; if image.isOdd then emptyOf h else alone h one.control s.hasAlpha image
  (go.1.reverse, still)

/-! ## A page -/

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L52-L68
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L300-L312
/-- What a page has of a file. -/
def film? (data : ByteArray) : Option Film := (open? data).map fun own => match own.front.findSome? countsOf with
  | none => { still := own.still, size? := own.exif.size? }
  | some (count, plays) =>
    let show_ (p : Picture) : Picture := { p with pixels := converted divided p.pixels }
    let (all, still) := own.frames count
    { still := show_ still, frames := all.map fun (c, p) => { picture? := p.map show_, milliseconds := least (timeOf c) }, plays := if plays = 0 then none else some plays }

end Images.Png.Browser.Firefox
