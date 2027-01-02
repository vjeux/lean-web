/- Ported from the crates `png` 0.18.1 and `fdeflate` 0.3.7, and under their licenses, which are in `spec-data/png-crate/0.18.1/LICENSE.md`. -/
import Compression.Zlib
import Images.Png.Browser.Rows

/-!
# What the crate `png` reads of a PNG file, in Chromium (spec 066 FR9, FR15)

Chromium 159.0.8154.112 has the crate `png` 0.18.1 with `fdeflate`: what it does with a chunk, where the next frame of an animation begins (`decoder/stream.rs`, `decoder/mod.rs`, `decoder/read_decoder.rs`), and how much of the image data it gives out (`decoder/unfiltering_buffer.rs`).
-/

namespace Images.Png.Browser

open Images.Gen.Png Compression

/-! ## Profiles -/

-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/decoder/stream.rs#L1701-L1742
/-- The profile of a chunk `iCCP` (`parse_iccp_raw`), whose names may have 80 bytes. It has to be a right stream, into which nobody looks, and may have 64 MiB. -/
def crateProfile? (data : ByteArray) : Option ByteArray := do
  let own := Zlib.decode (data.extract (← profileAt? 80 data) data.size) { output := some (2 ^ 26) } .zlib
  match own.ended with
  | .done => some own.output
  | _ => none

/-! ## Chunks -/

/-- What the crate does with the chunks in front of some image data: an error, or what it knows then and where it is. The chunks with text are passed over. `next` is the number that the next chunk of the animation has. -/
structure Crate where
  said : Said
  next : Nat := 0
  hasFrames : Bool := false
  /-- Whether image data have been there. -/
  isBehind : Bool := false
  /-- Whether a chunk `iCCP` has been there, right or not. -/
  hasProfile : Bool := false

-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/decoder/stream.rs#L1038-L1699
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/common.rs#L181-L191
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/common.rs#L214-L223
/-- One chunk that isn't the header or image data; none for an error. -/
def Crate.chunk (own : Crate) (c : Found) : Option Crate := do
  let name := nameOf c.type
  let s := own.said
  let h := s.header
  let keep (said : Said) : Option Crate := some { own with said }
  let isIn (least most : Nat) : Bool := least ≤ c.length && c.length ≤ most
  -- A length is looked at before the data, and the sum behind them.
  -- Behind an end nothing is read any more, and data of a frame have to come behind its `fcTL` and the image data.
  if ["IHDR", "IEND", "fdAT"].contains name then none
  if name = "PLTE" && !isIn 3 768 || name = "fcTL" && !isIn 26 26 then none
  if isCritical c.type && name ≠ "PLTE" then none
  if !c.isWhole then none
  if !c.isRight then if isCritical c.type then none else return own
  let isEarly := !own.isBehind
  let data := c.data
  match name with
  | "PLTE" => if s.palette.isSome then none else keep { s with palette := some (colorsFrom data) }
  | "sBIT" => if isEarly && s.palette.isNone && s.significant.isNone && isSignificant h data then keep { s with significant := some data } else some own
  | "tRNS" =>
    if s.clear.isSome || !isIn 1 256 then some own else match h.type with
      | .greyscale => if 2 ≤ data.size then keep { s with clear := some (if h.bitDepth < 16 then ⟨#[0, data[1]?.getD 0]⟩ else data) } else some own
      | .truecolor =>
        if 6 ≤ data.size then keep { s with clear := some (if h.bitDepth < 16 then ⟨#[0, data[1]?.getD 0, 0, data[3]?.getD 0, 0, data[5]?.getD 0]⟩ else data) } else some own
      | .indexedColor => if s.palette.isSome && isEarly then keep { s with clear := some data } else some own
      | _ => some own
  | "gAMA" => if isEarly && s.gamma.isNone && isIn 4 4 && Raster.bigEndian data 0 4 ≠ 0 then keep { s with gamma := some (Raster.bigEndian data 0 4) } else some own
  | "cHRM" => if isEarly && s.points.isNone && isIn 32 32 then keep { s with points := some (numbersFrom data) } else some own
  | "sRGB" => if isEarly && !s.isSrgb && isIn 1 1 && byteAt data 0 < 4 then keep { s with isSrgb := true } else some own
  | "cICP" =>
    if s.codes.isSome || s.palette.isSome || !isEarly || !isIn 4 4 then some own
    -- This is an error of reading there, and not one of the format, so it ends the file.
    else if 1 < byteAt data 3 || byteAt data 2 ≠ 0 then none
    else keep { s with codes := some data }
  | "cLLI" => if s.brightest.isNone && isIn 8 8 then keep { s with brightest := some (Raster.bigEndian data 0 4) } else some own
  | "mDCV" => if s.brightestSeen.isSome || s.palette.isSome || !isEarly || !isIn 24 24 then some own else keep { s with brightestSeen := some (Raster.bigEndian data 16 4) }
  | "iCCP" => if isEarly && !own.hasProfile then some { own with hasProfile := true, said := { s with profile? := crateProfile? data } } else some own
  | "eXIf" => if s.exif.isNone then keep { s with exif := some data } else some own
  | "acTL" =>
    let (frames, plays) := (Raster.bigEndian data 0 4, Raster.bigEndian data 4 4)
    if isEarly && s.animation.isNone && isIn 8 8 && frames ≠ 0 && frames < 2 ^ 31 && plays < 2 ^ 31 then keep { s with animation := some (frames, plays) } else some own
  | "fcTL" => do
    let control ← controlFrom data
    guard (control.sequence_number = own.next && control.dispose_op ≤ 2 && control.blend_op ≤ 1 && isInside h control)
    guard (own.isBehind || control.x_offset = 0 && control.y_offset = 0 && control.width = h.width && control.height = h.height)
    return { own with next := own.next + 1, hasFrames := true, said := { s with first := some control } }
  | _ => some own

/-! ## Image data -/

-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/fdeflate-v0_3/src/decompress.rs#L879-L1022
/-- How much of its output `fdeflate` has given when it finds an error: whole calls only, each of which has room for 8,192 bytes and ends with the bytes that `BufReader` has, 32,768 from the start of the file on, or with a chunk. `ends` are the
ends of the chunks in the compressed data, and `start` is the place of these in the file. -/
def givenBefore (data : ByteArray) (used size start : Nat) (ends : List Nat) : Nat :=
  let places := ends ++ ((List.range ((start + used) / 32768 + 1)).map fun k => 32768 * k - start)
  let last := places.foldl (fun best p => if p ≤ used then max best p else best) 0
  let before := if last = 0 then 0 else (Compression.Zlib.decode (data.extract 0 last) {} .zlib).output.size
  before + (size - before) / 8192 * 8192

-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/decoder/unfiltering_buffer.rs#L109-L322
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/decoder/mod.rs#L700-L730
/-- The filtered lines of an image: their bytes, of how many of them the lines are given out, and whether an error of `fdeflate` ends them, behind which the reader gives nothing any more.

Lines that came before an error are kept, but the crate gives a line only when its bytes are 32 KB behind the last ones, or when the data end: with the file, with their stream, or with all that the image needs. -/
def inflate (h : Header) (run : Run) (start : Nat) (ends : List Nat) : ByteArray × Nat × Bool :=
  let needed := h.filteredSize
  -- A pass without a column has a byte for the filter of each of its lines there, for which the crate waits, too.
  let more := (h.passes.filter fun p => p.width h.width = 0).foldl (fun n p => n + (h.height + p.rowStep - 1 - p.row) / p.rowStep) 0
  let own := Compression.Zlib.decode run.data { output := some (needed + more) } .zlib
  let size := min needed own.output.size
  let isAll := own.output.size = needed + more || match own.ended with
    | .done => true
    | .needsInput => run.isCut
    -- Nobody asks for the check value there.
    | .error .dataCheck => true
    | _ => false
  if isAll then (own.output, size, false)
  else
    let given := match own.ended with | .needsInput => size | _ => givenBefore run.data own.used size start ends
    (own.output, given - 32768, true)

/-! ## Frames -/

/-- Where the compressed data of a run end in each of its chunks. -/
def endsOf (run : Run) : List Nat := (run.chunks.foldl (init := (([] : List Nat), 0)) fun (all, n) c => ((n + c.size) :: all, n + c.size)).1

/-- The place of the data of a chunk in the file. -/
def placeOf (chunks : Array Found) (i : Nat) : Nat := (List.range i).foldl (fun n k => n + 12 + (chunks[k]?.getD default).length) 16

-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/decoder/read_decoder.rs#L113-L134
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/decoder/stream.rs#L855-L1037
/-- Chunks `fdAT` from one on, which have the numbers from `next` on. Nobody minds a wrong sum of theirs. Behind them stands the number that comes next. -/
def dataRun (chunks : Array Found) : (fuel i next : Nat) → (out : Run) → Run × Nat
  | 0, _, next, out => (out, next)
  | fuel + 1, i, next, out => match chunks[i]? with
    | none => ({ out with isCut := true }, next)
    | some c =>
      if nameOf c.type ≠ "fdAT" then ({ out with next := i }, next) else
        let data := c.data.extract 4 c.data.size
        let own := { out with data := out.data ++ data, chunks := out.chunks ++ [data], next := i + 1 }
        if c.length < 4 || 4 ≤ c.data.size && Raster.bigEndian c.data 0 4 ≠ next then ({ out with broken := some out.data.size }, next)
        else if c.isWhole then dataRun chunks fuel (i + 1) (next + 1) own
        else ({ own with broken := some own.data.size, isCut := true }, next)

/-- Whether the chunks of a run are right up to the next one behind them, so that the crate comes to the frame behind (`finish_decoding_image_data`). Nobody looks at the compressed data on this way. -/
def Run.isPassed (own : Run) : Bool := own.broken.isNone && !own.isCut

-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/decoder/read_decoder.rs#L92-L107
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/png-v0_18/src/decoder/mod.rs#L341-L394
/-- The chunks between two frames (`read_until_image_data`), up to the image data of the next one. None for an error, or the end of the file. -/
def Crate.toNext (chunks : Array Found) : (fuel i : Nat) → (own : Crate) → (hasNew : Bool) → Option (Crate × Nat)
  | 0, _, _, _ => none
  | fuel + 1, i, own, hasNew => match chunks[i]? with
    | none => none
    | some c => match nameOf c.type with
      | "fdAT" => if hasNew && 4 ≤ c.length then some (own, i) else none
      | "IEND" | "IDAT" => none
      | name => do Crate.toNext chunks fuel (i + 1) (← own.chunk c) (hasNew || name = "fcTL" && c.isRight)

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L582-L593
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L1267-L1303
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

end Images.Png.Browser
