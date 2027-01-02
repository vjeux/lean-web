/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. What is from Skia and from libpng is under their licenses, which are in `spec-data/skia/m159/LICENSE.md` and `spec-data/libpng/1.6.59/LICENSE.md`. -/
import Images.Browser.Firefox
import Images.Exif.Browser.Firefox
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

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L2724-L2895
/-- What the chunks of an animation in front of the image data say: how many frames and plays, the number that comes next, and the frame that the image data are. -/
structure Begins where
  counts : Option (Nat × Nat) := none
  next : Nat := 0
  first : Option fcTL := none

/-- One of them more (`png_handle_acTL`, `png_handle_fcTL`, `png_ensure_sequence_number`). Nobody asks for their sums. A first frame of another size than the image counts for nothing, and the image data are no frame then. None for an error, with which nothing of the file is shown. -/
def Begins.add (h : Header) (own : Begins) (c : Found) : Option Begins := do
  let big (i : Nat) : Nat := Raster.bigEndian c.data i 4
  match nameOf c.type with
  | "acTL" =>
    if own.counts.isSome || c.length ≠ 8 then return own
    guard (big 0 < 2 ^ 31 && big 4 < 2 ^ 31)
    return if big 0 = 0 then own else { own with counts := some (big 0, big 4) }
  | "fcTL" =>
    guard (4 ≤ c.length && big 0 = own.next)
    let own := { own with next := own.next + 1 }
    if own.first.isSome || c.length ≠ 26 then return own
    guard ([4, 8, 12, 16].all fun i => big i < 2 ^ 31)
    let control ← controlFrom c.data
    if control.x_offset ≠ 0 || control.y_offset ≠ 0 || control.width ≠ h.width || control.height ≠ h.height then return own
    guard (control.dispose_op ≤ 2 && control.blend_op ≤ 1)
    return { own with first := some control }
  | _ => return own

/-- A file up to its image data. -/
structure Opened extends Begun where
  said : Said
  begins : Begins
  /-- What becomes of its colors; none where nothing does, and then libpng corrects the gamma. -/
  change? : Option Change
  /-- Whether the last bytes of the file are a chunk `fcTL`. -/
  endsWithControl : Bool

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
  let (said, begins) ← own.front.foldlM (init := (({ header := h } : Said), ({} : Begins))) fun (s, b) c => do return (← Libpng.chunk s true c, ← b.add h c)
  guard (!(h.type = .indexedColor && said.palette.isNone) && h.width * h.height < 2 ^ 29)
  let size := own.chunks.foldl (fun n c => n + 12 + c.length) 8
  return { own with said, begins, change? := changeOf? said, endsWithControl := size = data.size && own.chunks.back?.any (nameOf ·.type = "fcTL") }

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L595-L611
/-- What its `eXIf` says to a page: the way up, and the size of an element by the resolution. One with `acTL` isn't asked. -/
def Opened.exif (own : Opened) : Images.Exif.Said := match own.said.exif, own.begins.counts with
  | some data, none => (Images.Exif.Browser.firefox? data 0 own.header.width own.header.height).getD {}
  | _, _ => {}

/-! ## Interlaced images -/

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L740-L749
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L838-L935
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngpread.c#L767-L1039
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L4628-L4880
/-- The pixels of an interlaced image that Exif turns, before it is turned. Firefox doesn't ask libpng to put the passes together then, so that every row of a pass becomes a row of the image, and each pass begins with the first one again. Behind the pixels of the pass stands what libpng's buffer, which is 0 at first, still has: of 16 bits that have become 8, and of rows before. -/
def unwoven (s : Said) (colors : Colors) (isCorrected isGray : Bool) (lines : ByteArray) (done : Nat) : Array UInt32 :=
  let h := s.header
  let bytes (start k : Nat) : List UInt8 :=
    let c := colors.pixel lines start k
    (if isGray then [c.toUInt8] else [(c >>> 16).toUInt8, (c >>> 8).toUInt8, c.toUInt8]) ++ if s.hasAlpha then [(c >>> 24).toUInt8] else []
  let wide (start k : Nat) : List UInt8 :=
    let two (i : Nat) : List UInt8 := let v := sampleAt 16 lines start i; [(v / 256).toUInt8, v.toUInt8]
    let tone (i : Nat) : List UInt8 := if isCorrected then let t := colors.tones.wide (sampleAt 16 lines start i); [t, t] else two i
    let gray (i : Nat) : List UInt8 := if isGray then tone i else tone i ++ tone i ++ tone i
    let clear : List UInt8 := if s.hasAlpha then let a := (colors.pixel lines start k >>> 24).toUInt8; [a, a] else []
    match h.type with
    | .greyscale => gray k ++ clear
    | .greyscaleWithAlpha => gray (2 * k) ++ two (2 * k + 1)
    | .truecolor => tone (3 * k) ++ tone (3 * k + 1) ++ tone (3 * k + 2) ++ clear
    | .truecolorWithAlpha => tone (4 * k) ++ tone (4 * k + 1) ++ tone (4 * k + 2) ++ two (4 * k + 3)
    | .indexedColor => []
  let size := (if isGray then 1 else 3) + if s.hasAlpha then 1 else 0
  let over (new old : ByteArray) : ByteArray := new ++ old.extract new.size old.size
  let go := (linesOf h).foldl (init := (Array.replicate (h.width * h.height) (0 : UInt32), (⟨.replicate (8 * h.width) 0⟩ : ByteArray), 0, done)) fun (out, row, start, left) one =>
    let here := min left one.rows
    let (out, row) := here.fold (init := (out, row)) fun y _ (out, row) =>
      let made (f : Nat → Nat → List UInt8) : ByteArray := ⟨((List.range one.pixels).flatMap (f (start + y * one.bytes))).toArray⟩
      let row := over (made bytes) (if h.bitDepth = 16 then over (made wide) row else row)
      let at_ (i : Nat) : UInt8 := row[i]?.getD 0
      (h.width.fold (init := out) fun x _ out =>
        let (i, a) := (size * x, if s.hasAlpha then at_ (size * x + size - 1) else 255)
        out.set! (y * h.width + x) (if isGray then argb a (at_ i) (at_ i) (at_ i) else argb a (at_ i) (at_ (i + 1)) (at_ (i + 2))), row)
    (out, row, start + one.rows * one.bytes, left - here)
  go.1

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
  -- One that is too small or too large is not corrected, and none where qcms does it. What is 128 or more counts as it is, in 100,000ths (`convert_gamma_value`).
  let gamma := if own.change?.isNone then (s.gamma.map fun v => if 2147483000 < v then 0 else if v < 12800000 then v else (v + 50000) / 100000).filter fun v => 1000 ≤ v && v ≤ 10000000 else none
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
    if h.interlaced && own.exif.way ≠ {} then (change (unwoven s colors (gamma.any Libpng.isCorrected) isGrayFirst read.lines read.count), next)
    else if read.isWhole || isFrame || !h.interlaced then (change (paint h pixel 0 read.count), next)
    -- The colors are interpolated as they stand there: behind what changes them and multiplied by alpha, where a picture has one, and before that otherwise, but for a profile for gray.
    else if s.hasAlpha then interpolated h (fun start k => seen (pixel start k)) ground ground read.count (if own.change?.isSome && !isGrayFirst then 2 else 1)
    else if isGrayFirst then interpolated h (fun start k => seen (pixel start k)) ground ground read.count 0
    else let (all, next) := interpolated h pixel ground 0 read.count 1; (change all, next)
  { isWhole := read.isWhole, isOdd := read.isOdd, next, isFirstPass, pixels }

/-! ## Behind the first image data -/

/-- How the reading of a file ends: with its last chunk, with the file, with an error behind which what came is shown (`mErrorIsRecoverable`: a wrong sum, or a type that isn't one), or with one that takes the picture along. -/
inductive Ending where
  | done
  | cut
  | forgiven
  | lost
deriving DecidableEq

/-- Where libpng is behind the first chunk of image data, and the frames that it has begun, the last one first. One without a control is the image, where that is no frame. -/
structure Walk where
  /-- The number that the next chunk of the animation has. -/
  next : Nat
  /-- `num_frames_read` and `num_frames`. -/
  read : Nat := 0
  total : Nat
  /-- Whether it is among the image data (`PNG_READ_IDAT_MODE`). -/
  isIn : Bool := true
  /-- Whether zlib is through with them (`PNG_FLAG_ZSTREAM_ENDED`). -/
  isEnded : Bool := false
  /-- Whether a row had a filter that isn't one. -/
  isOdd : Bool := false
  /-- `PNG_HAVE_fcTL`. -/
  hasControl : Bool
  frames : List (Option fcTL × Run)

/-- More compressed data for the last frame. Those behind the end of a stream are passed over. -/
def Walk.give (own : Walk) (h : Header) (data : ByteArray) : Walk := match own.frames with
  | (c, run) :: more =>
    if own.isEnded then own else
      let run := { run with data := run.data ++ data, chunks := run.chunks ++ [data] }
      let h := (c.map (sizedAs h)).getD h
      let rows := Libpng.rows false run.chunks (sizesOf h)
      { own with frames := (c, run) :: more, isEnded := rows.isEnded, isOdd := (Read.of h rows.data rows.given).isOdd }
  | [] => own

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngpread.c#L181-L389
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngpread.c#L505-L642
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L2724-L2894
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L3295-L3405
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L1080-L1098
/-- One chunk more (`png_push_read_IDAT`, `png_push_read_chunk`), and the end of the reading, if it is one. -/
def Walk.step (h : Header) (own : Walk) (c : Found) : Walk × Option Ending :=
  let name := nameOf c.type
  let ends (e : Ending) : Walk × Option Ending := (own, some e)
  -- `png_crc_finish`
  let pass (own : Walk) : Walk × Option Ending := (own, if !c.isWhole then some .cut else if !c.isRight && isCritical c.type then some .forgiven else none)
  -- "bad adaptive filter value"
  let given (own : Walk) : Walk × Option Ending := if own.isOdd then (own, some .lost) else pass own
  -- `png_ensure_sequence_number`
  let numbered (f : Walk → Walk × Option Ending) : Walk × Option Ending :=
    if c.length < 4 then ends .lost else if c.data.size < 4 then ends .cut else if Raster.bigEndian c.data 0 4 ≠ own.next then ends .lost else f { own with next := own.next + 1 }
  -- Behind image data twelve bytes have to be there before anything is looked at.
  if own.isIn && c.left < 12 then ends .cut
  else if 2 ^ 31 ≤ c.length then ends .lost
  else if own.isIn && name = "IDAT" && own.read = 0 then given (own.give h c.data)
  else if own.isIn && name = "fdAT" && own.read ≠ 0 then numbered fun own => given (own.give h (c.data.extract 4 c.data.size))
  else if own.isIn && !own.isEnded then if own.read = 0 || name = "IEND" then ends .lost else pass own
  -- The type of a chunk right behind image data isn't looked at.
  else if !own.isIn && !isTypeIn159 c.type then ends .forgiven
  else
    let own := if own.isIn then { own with isIn := false, read := own.read + 1 } else own
    if own.read < own.total then match name with
      | "IDAT" => if own.hasControl || 1 < own.read then ends .lost else pass own
      | "fdAT" =>
        if own.hasControl then numbered fun o => given ({ own with next := o.next, isIn := true }.give h (c.data.extract 4 c.data.size))
        else if own.read < 2 then ends .lost else if !c.isWhole then ends .cut else numbered fun o => ({ own with next := o.next }, none)
      | "fcTL" =>
        if !c.isWhole then ends .cut else numbered fun o =>
          match if c.length = 26 then controlFrom c.data else none with
          | some control =>
            if isInside h control && control.dispose_op ≤ 2 && control.blend_op ≤ 1 then ({ own with next := o.next, hasControl := true, isEnded := false, frames := (some control, { next := 0 }) :: own.frames }, none)
            else ends .lost
          | none => ends .lost
      | "IEND" => if !c.isWhole then ends .cut else if c.isRight then ends .done else ends .forgiven
      | _ => pass own
    else match name with
      | "IDAT" => pass { own with isIn := true }
      | "IHDR" => if c.length ≠ 13 then ends .lost else if c.isWhole then ends .lost else ends .cut
      | "IEND" => if c.isWhole then ends .done else ends .cut
      | "PLTE" => if !c.isWhole then ends .cut else if h.type ≠ .indexedColor then (own, none) else if c.isRight then ends .lost else ends .forgiven
      | "fcTL" => if !c.isWhole then ends .cut else numbered fun o => ({ own with next := o.next }, none)
      | _ => if !c.isWhole then ends .cut else if !isCritical c.type then (own, none) else if c.isRight then ends .lost else ends .forgiven
where
  isTypeIn159 (type : ByteArray) : Bool := Libpng.hasLetters type && byteAt type 2 / 32 % 2 = 0

/-- All chunks from the image data on. A file that has no end ends with what came. -/
def Walk.all (h : Header) (own : Walk) : List Found → Walk × Ending
  | [] => (own, .cut)
  | c :: more => match own.step h c with
    | (own, none) => own.all h more
    | (own, some e) => (own, e)

/-! ## Frames -/

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/opts/SkBlitRow_opts.h#L74-L88
/-- The same by Skia's routine for rows of pixels, which Firefox calls by itself and which approximates the quotient (`SkPMSrcOver`). -/
def overRow (own below : UInt32) : UInt32 :=
  let rest := (256 : UInt32) - own >>> 24
  bytewise (fun s d => s + d * rest / 256) own below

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

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L386-L457
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L1000-L1098
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrutil.c#L2851-L2861
/-- All of a file from its image data on: the frames that it has begun, and how the reading ended. An animation whose image data are no frame has one more for libpng. -/
def Opened.walk (own : Opened) : Walk × Ending :=
  let b := own.begins
  let total := match b.counts with | some (count, _) => if b.first.isSome then count else count + 1 | none => 0
  let start : Walk := { next := b.next, total, hasControl := b.first.isSome, frames := [(b.first, { next := 0 })] }
  start.all own.header (own.chunks.toList.drop own.first)

/-- The static image. An error that isn't a wrong sum takes the whole picture with it, also one far behind the image data. -/
def Opened.still (own : Opened) : Picture :=
  let h := own.header
  let (walk, ending) := own.walk
  let pixels := match walk.frames.getLast? with
    | some (_, run) => if ending = .lost then .replicate (h.width * h.height) 0 else let image := kept own h run; if own.said.hasAlpha then converted divided image.pixels else image.pixels
    | none => #[]
  turned own.exif.way { width := h.width, height := h.height, pixels }

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L417-L457
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L1000-L1078
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/Decoder.cpp#L191-L243
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/Decoder.cpp#L338-L429
/-- The frames of a file with `acTL`, and what an element has of the first one, which it gets by itself (`FIRST_FRAME_ONLY`): its reader stops where the next one begins, and an error before that leaves nothing, but for a wrong sum with a frame begun. A frame that an error ends stays with the rows that came. It lies on the last one before it that isn't taken back (`mRestoreFrame`), and what isn't opaque anywhere replaces what is below it. -/
def Opened.frames (own : Opened) : List (fcTL × Option Picture) × Picture :=
  let s := own.said
  let h := own.header
  let (walk, ending) := own.walk
  let isHidden := own.begins.first.isNone
  let begun := walk.frames.reverse.filterMap fun (c, run) => c.map (·, run)
  -- A frame behind another one is made when more of the file comes.
  let begun := match walk.frames with
    | (some _, run) :: _ :: _ => if run.chunks.isEmpty && own.endsWithControl && !(isHidden && begun.length = 1) then begun.dropLast else begun
    | _ => begun
  let go := (begun.take walk.total).foldl (init := (([] : List (fcTL × Option Picture)), (none : Option (fcTL × Picture)))) fun (out, base?) (c, run) =>
    let image := kept own (sizedAs h c) run (!out.isEmpty)
    let p := onCanvas h c s.hasAlpha base? image
    ((c, some p) :: out, if c.dispose_op = 2 then base? else some (c, p))
  let still := match begun, ending with
    | [_], .lost | [], _ => emptyOf h
    | (c, run) :: _, _ => alone h c s.hasAlpha (kept own (sizedAs h c) run)
  (go.1.reverse, still)

/-! ## A page -/

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L52-L68
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsPNGDecoder.cpp#L300-L312
/-- What a page has of a file. -/
def film? (data : ByteArray) : Option Film := (open? data).map fun own => match own.begins.counts with
  | none => { still := own.still, size? := own.exif.size? }
  | some (_, plays) =>
    let show_ (p : Picture) : Picture := { p with pixels := converted divided p.pixels }
    let (all, still) := own.frames
    { still := show_ still, frames := all.map fun (c, p) => { picture? := p.map show_, milliseconds := least (timeOf c) }, plays := if plays = 0 then none else some plays }

end Images.Png.Browser.Firefox
