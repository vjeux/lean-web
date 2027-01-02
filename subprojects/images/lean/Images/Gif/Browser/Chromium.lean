/- Ported from Wuffs, Skia and Chromium, and under their licenses, which are in `spec-data/wuffs/0.3.3/LICENSE.md`, `spec-data/skia/m159/LICENSE.md` and `spec-data/chromium/159.0.8154.112/LICENSE.md`. -/
import Images.Gif.Browser.Blocks
import Images.Png.Browser.Order

/-!
# What Chromium makes of a GIF file (spec 066 FR2, FR9, FR12, FR15)

Chromium 159.0.8154.112 has Wuffs 0.3.3 (`std/gif/decode_gif.wuffs`, `std/lzw/decode_lzw.wuffs`) behind Skia's `SkWuffsCodec.cpp`, `SkCodec.cpp` and Blink's `skia_image_decoder_base.cc`. A frame whose codes are wrong or too few fails, and with it those that begin with what it shows.
-/

namespace Images.Gif.Browser.Chromium

open Images.Bmp (Picture argb)
open Images.Browser (Film fits blank)

structure State where
  out : Read
  control : Control := {}

-- From https://github.com/google/wuffs/blob/v0.3.3/std/gif/decode_gif.wuffs#L334-L434
-- From https://github.com/google/wuffs/blob/v0.3.3/std/gif/decode_gif.wuffs#L478-L517
-- From https://github.com/google/wuffs/blob/v0.3.3/std/gif/decode_gif.wuffs#L610-L805
/-- The blocks from byte `i` on (`decode_frame_config`, `skip_frame`). An error or the end of the data leaves the frames that were found. -/
def blocks (data : ByteArray) (colors : Array UInt32) : (fuel i : Nat) → State → Read
  | 0, _, s => s.out
  | fuel + 1, i, s =>
    let isFirst := s.out.frames.isEmpty
    let fail (_ : Unit) : Read := { s.out with hasFailed := true }
    let next (j : Option Nat) (s : State) : Read := j.elim { s.out with hasFailed := true } fun j => blocks data colors fuel j s
    if !has data i 1 then fail () else match byteAt data i with
    | 0x21 =>
      if !has data i 2 then fail () else match byteAt data (i + 1) with
      | 0xf9 =>
        -- Its form has to be right.
        if !has data i 8 || byteAt data (i + 2) ≠ 4 || byteAt data (i + 7) ≠ 0 then fail () else
          let bits := byteAt data (i + 3)
          let index := byteAt data (i + 6)
          let disposal := match bits / 4 % 8 with | 2 => Disposal.clear | 3 | 4 => .previous | _ => .keep
          blocks data colors fuel (i + 8) { s with control := { transparent := if bits % 2 = 1 then some index else none, index, disposal, delay := 10 * wordAt data (i + 4) } }
      | 0xff =>
        let isLoop := byteAt data (i + 2) = 11 && isLooping data (i + 3)
        let isCount := isLoop && has data (i + 14) 4 && byteAt data (i + 14) = 3 && byteAt data (i + 15) = 1
        -- It looks for another sub-block behind one that isn't three bytes long, also where that one is the end of the extension.
        next (behind data (if isLoop && byteAt data (i + 14) = 0 then i + 15 else i + 2)) (if isCount then { s with out := { s.out with loops := some (wordAt data (i + 16)) } } else s)
      | _ => next (behind data (i + 2)) s
    | 0x2c =>
      if !has data (i + 1) 8 then fail () else
        let (x, y, width, height) := (wordAt data (i + 1), wordAt data (i + 3), wordAt data (i + 5), wordAt data (i + 7))
        -- The canvas is as large as the screen and the first image need.
        let out := if isFirst then { s.out with width := max s.out.width (x + width), height := max s.out.height (y + height) } else s.out
        let bits := byteAt data (i + 9)
        let count := if 128 ≤ bits then 2 ^ (bits % 8 + 1) else 0
        let table := if 128 ≤ bits then colorsAt data (i + 10) count 0xff000000 else colors
        let f : Frame := { x, y, width, height, isInterlaced := bits / 64 % 2 = 1, control := s.control, colors := (s.control.transparent.map (table.set! · 0)).getD table }
        let j := i + 10 + 3 * count
        let own := pieces data (data.size - j) (j + 1) #[]
        let size? := if has data j 1 then some (byteAt data j) else none
        let out := { out with frames := out.frames.push ({ f with codeSize? := size?, blocks := own.blocks, isEnded := own.next?.isSome }, {}) }
        next (if size?.any (· ≤ 8) then own.next? else none) { s with control := {}, out }
    | _ => s.out

-- From https://github.com/google/wuffs/blob/v0.3.3/std/gif/decode_gif.wuffs#L112-L154
-- From https://github.com/google/wuffs/blob/v0.3.3/std/gif/decode_gif.wuffs#L522-L600
/-- A file up to its first image, or to its end without any. -/
def read? (data : ByteArray) : Option Read := do
  let bits := byteAt data 10
  let count := if 128 ≤ bits then 2 ^ (bits % 8 + 1) else 0
  guard (data.extract 0 6 = "GIF87a".toUTF8 || data.extract 0 6 = "GIF89a".toUTF8)
  guard (has data 0 (13 + 3 * count))
  let out := blocks data (colorsAt data 13 count 0xff000000) (data.size + 1) (13 + 3 * count) { out := { width := wordAt data 6, height := wordAt data 8 } }
  guard (!(out.frames.isEmpty && out.hasFailed) && out.width ≠ 0 && out.height ≠ 0 && fits out.width out.height)
  return out

/-- How many rows a row fills in the first frame, where nothing lets through what is below it. -/
def fillOf (pass : Nat) : Nat := match pass with | 0 => 8 | 1 => 4 | 2 => 2 | _ => 1

-- From https://github.com/google/wuffs/blob/v0.3.3/std/gif/decode_gif.wuffs#L919-L1023
/-- Whether a frame without a pixel is whole. Its codes are read as well, and a wrong one is an error until all rows are through (`decode_id_part2`): without a height that is from the beginning, but never with interlaced rows, and without a width it is with the first value. -/
def isWholeWithoutPixels (f : Frame) : Bool :=
  f.isEnded && f.codeSize?.any fun size => size ≤ 8 && (f.height = 0 && !f.isInterlaced ||
    match (Compression.Lzw.expand size (f.blocks.foldl (· ++ ·) .empty) {} .wuffs #[] (if f.height = 0 then none else some 1)).ended with | .error _ => false | _ => true)

-- From https://github.com/google/wuffs/blob/v0.3.3/std/gif/decode_gif.wuffs#L807-L1150
-- From https://github.com/google/wuffs/blob/v0.3.3/std/lzw/decode_lzw.wuffs#L132-L345
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkWuffsCodec.cpp#L657-L799
/-- The values of a frame laid on a canvas, as many as there are, and whether the frame is whole. -/
def drawn (canvas : Picture) (f : Frame) (isFirst isOver : Bool) : Picture × Bool :=
  if f.width = 0 || f.height = 0 then (canvas, isWholeWithoutPixels f) else
    let area := f.width * f.height
    let size := f.codeSize?.getD 9
    let own := Compression.Lzw.expand size (f.blocks.foldl (· ++ ·) .empty) {} .wuffs #[] (some area)
    let order := orderOf f.height f.isInterlaced
    let isFilled := isFirst && f.isInterlaced && f.control.transparent.isNone
    let p := ((own.output.size + f.width - 1) / f.width).fold (init := canvas) fun k _ p =>
      let (pass, y) := order.getD k (0, 0)
      let count := min f.width (own.output.size - k * f.width)
      let rows := if isFilled && count = f.width then min (fillOf pass) (f.height - y) else 1
      if p.height ≤ f.y + y then p else rows.fold (init := p) fun n _ p => (min count (p.width - f.x)).fold (init := p) fun x _ p =>
        let c := f.colors[byteAt own.output (k * f.width + x)]?.getD 0xff000000
        if c = 0 && isOver then p else put p (f.x + x) (f.y + y + n) c
    (p, area ≤ own.output.size && f.isEnded)

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkWuffsCodec.cpp#L348-L359
/-- The part of a frame that is on the canvas, as the control of a PNG frame, whose order of frames Skia has for both (`setAlphaAndRequiredFrame`). One that lets nothing through doesn't need what is below it. -/
def asControl (out : Read) (f : Frame) : Images.Gen.Png.fcTL :=
  let (x, y) := (min f.x out.width, min f.y out.height)
  { sequence_number := 0, width := min (f.x + f.width) out.width - x, height := min (f.y + f.height) out.height - y, x_offset := x, y_offset := y, delay_num := 0, delay_den := 0,
    dispose_op := match f.control.disposal with | .keep => 0 | .clear => 1 | .previous => 2, blend_op := if f.control.transparent.isSome then 1 else 0 }

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkWuffsCodec.cpp#L801-L871
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/skia/skia_image_decoder_base.cc#L248-L509
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkCodec.cpp#L381-L476
/-- The frames of a file, and what an element has of the first one, which is all that came of it. One that fails has no picture, as little as those that need it. -/
def frames (out : Read) : List (Frame × Option Picture) × Picture :=
  let needs := Images.Png.Browser.requiredFrames { width := out.width, height := out.height, type := .truecolorWithAlpha, bitDepth := 8, interlaced := false } true (out.frames.map fun (f, _) => asControl out f)
  let all := out.frames.zipIdx.foldl (init := (#[] : Array (Frame × Option Picture × Picture))) fun done ((f, _), i) =>
    let need := (needs[i]?).join
    let ground? : Option Picture := match need with
      | none => some (blank out.width out.height)
      | some k => (done[k]?).bind fun (b, p?, _) => p?.map fun p => if b.control.disposal = .clear then cleared p b else p
    let (p, isWhole) := drawn (ground?.getD (blank out.width out.height)) f (i = 0) need.isSome
    done.push (f, if isWhole && ground?.isSome then some p else none, p)
  (all.toList.map fun (f, p?, _) => (f, p?), (all[0]?.map (·.2.2)).getD (blank out.width out.height))

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkWuffsCodec.cpp#L889-L900
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/skia/skia_image_decoder_base.cc#L131-L202
/-- What a page has of a file. -/
def film? (data : ByteArray) : Option Film := (read? data).map fun out =>
  let (all, still) := frames out
  { still, frames := all.map fun (f, p) => { picture? := p, milliseconds := f.control.delay }, plays := playsOf out.loops (if 1 < all.length then some 1 else none) }

end Images.Gif.Browser.Chromium
