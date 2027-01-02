/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. -/
import Images.Gif.Browser.Blocks

/-!
# What Firefox makes of a GIF file (spec 066 FR2, FR9, FR12, FR15)

Firefox 162.0.2 has `nsGIFDecoder2.cpp`, `Decoder.cpp` and `SurfaceFilters.h`. A frame ends where its data end, and a wrong code ends the file.
-/

namespace Images.Gif.Browser.Firefox

open Images.Bmp (Picture argb)
open Images.Browser (Film fits blank least)
open Compression (Lzw.Table)

/-- What is known of a file while it is read. The table of codes stays from one image to the next. -/
structure State where
  out : Read
  control : Control := {}
  table : Lzw.Table := #[]

/-- How many rows of a frame are seen. -/
def seen (out : Read) (f : Frame) : Nat := if out.width ≤ f.x then 0 else min f.height (out.height - f.y)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L344-L468
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L980-L1103
/-- An image whose codes stand there: its values, and whether the file goes on behind it. All codes up to the last pixel that is seen are looked at, and those of an interlaced image up to the last one. Behind it a sub-block with the length of the trailer's byte ends the file. -/
def State.image (s : State) (f : Frame) (size : Nat) : State × Bool :=
  let area := f.width * (if f.isInterlaced then f.height else seen s.out f)
  let own := Compression.Lzw.expand size (f.blocks.foldl (· ++ ·) .empty) {} .firefox s.table (some area)
  let isWhole := area ≤ own.output.size
  let isWrong := !isWhole && match own.ended with | .needsInput => false | _ => true
  let isCut := isWhole && (f.blocks.foldl (init := (0, false)) fun (n, isCut) b => (n + b.size, isCut || own.used ≤ n && n ≠ 0 && b.size = 0x3b)).2
  let s := { s with table := own.table, control := {}, out := { s.out with frames := s.out.frames.push (f, { values := own.output, isWrong }) } }
  -- In the first image a wrong code is an error.
  (if isWrong && s.out.frames.size = 1 then { s with out := { s.out with hasFailed := true } } else s, !isWrong && !isCut)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L748-L789
/-- How often a file is played, by the sub-blocks behind the identifier, and the place behind them. An error for one that nobody knows. -/
def loops (data : ByteArray) : (fuel i : Nat) → (known : Option Nat) → Option Nat × Except Bool Nat
  | 0, _, known => (known, .error false)
  | fuel + 1, i, known =>
    let size := byteAt data i
    if !has data i 1 then (known, .error false) else if size = 0 then (known, .ok (i + 1)) else
      let size := max size 3
      if !has data (i + 1) size then (known, .error false)
      else match byteAt data (i + 1) % 8 with
        | 1 => loops data fuel (i + 1 + size) (some (wordAt data (i + 2)))
        | 2 => loops data fuel (i + 1 + size) known
        | _ => (known, .error true)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L622-L745
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L791-L978
/-- The blocks from byte `i` on (`DoDecode`). `isOld` is for the version 87a, whose only image is the whole picture. -/
def blocks (data : ByteArray) (isOld : Bool) (depth : Nat) (colors : Array UInt32) : (fuel i : Nat) → State → Read
  | 0, _, s => s.out
  | fuel + 1, i, s =>
    let isFirst := s.out.frames.isEmpty
    if !has data i 1 then s.out else match byteAt data i with
    | 0x21 =>
      let (label, size) := (byteAt data (i + 1), byteAt data (i + 2))
      let next (j : Option Nat) (s : State) : Read := j.elim s.out fun j => blocks data isOld depth colors fuel j s
      if !has data i 3 then s.out
      else if size = 0 then blocks data isOld depth colors fuel (i + 3) s
      else if label = 0xf9 then
        let size := max size 4
        if !has data (i + 3) size then s.out else
          let bits := byteAt data (i + 3)
          let index := byteAt data (i + 6)
          let disposal := match bits / 4 % 8 with | 2 => Disposal.clear | 3 | 4 => .previous | _ => .keep
          next (behind data (i + 3 + size)) { s with control := { transparent := if bits % 2 = 1 then some index else none, index, disposal, delay := 10 * wordAt data (i + 4) } }
      else if label = 0xff && size = 11 && has data (i + 3) 11 && isLooping data (i + 3) then
        let (own, place) := loops data (data.size + 1) (i + 14) s.out.loops
        let s := { s with out := { s.out with loops := own } }
        match place with
        | .ok j => blocks data isOld depth colors fuel j s
        | .error _ => s.out
      else next (behind data (i + 2)) s
    | 0x2c =>
      if !has data (i + 1) 9 then s.out else
        let (x, y, width, height, bits) := (wordAt data (i + 1), wordAt data (i + 3), wordAt data (i + 5), wordAt data (i + 7), byteAt data (i + 9))
        let isMoved := isFirst && (s.out.height < height || s.out.width < width || isOld)
        let out := { (if isMoved then { s.out with width, height } else s.out) with isSized := true }
        let (x, y) := if isMoved then (0, 0) else (x, y)
        let (width, height) := if width = 0 || height = 0 then (out.width, out.height) else (width, height)
        if width = 0 || height = 0 || !fits out.width out.height then out else
          let isOwn := 128 ≤ bits
          let depth' := if isOwn then bits % 8 + 1 else depth
          -- An index has as many bits as the table, and more where the one that stands for nothing needs them.
          let mask := 2 ^ (((List.range' depth' (8 - depth')).find? fun k => s.control.index < 2 ^ k).getD 8)
          let count := if isOwn then 2 ^ depth' else 0
          let table := if isOwn then colorsAt data (i + 10) count 0xffffffff else colors
          let table : Array UInt32 := .ofFn fun k : Fin 256 => if s.control.transparent = some (k % mask) then 0 else table[k % mask]?.getD 0xffffffff
          let f : Frame := { x, y, width, height, isInterlaced := bits / 64 % 2 = 1, control := s.control, colors := table }
          let j := i + 10 + 3 * count
          let s := { s with out }
          if !has data j 1 then { out with frames := out.frames.push (f, {}) } else
            let size := byteAt data j
            let own := pieces data (data.size - j) (j + 1) #[]
            let f := { f with codeSize? := some size, blocks := own.blocks, isEnded := own.next?.isSome }
            -- Such an image is an error, and behind the first one it is none of the frames.
            if 12 < size then (if isFirst then { out with frames := #[(f, {})], hasFailed := true } else out) else
              let (s, goesOn) := s.image f size
              match goesOn, own.next? with
              | true, some j => blocks data isOld depth colors fuel j s
              | _, _ => s.out
    -- The trailer, and every other byte, ends the file.
    | _ => s.out

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L553-L620
/-- A file, if it begins like one and has a size. What fails behind the first image takes nothing away. -/
def read? (data : ByteArray) : Option Read := do
  let bits := byteAt data 10
  let count := if 128 ≤ bits then 2 ^ (bits % 8 + 1) else 0
  let isOld := data.extract 0 6 = "GIF87a".toUTF8
  guard (isOld || data.extract 0 6 = "GIF89a".toUTF8)
  let out := blocks data isOld (bits % 8 + 1) (colorsAt data 13 count 0xffffffff) (data.size + 1) (13 + 3 * count) { out := { width := wordAt data 6, height := wordAt data 8 } }
  -- Without an image nobody knows the size.
  guard out.isSized
  return out

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/SurfaceFilters.h#L371-L417
/-- How far above a row the rows are filled with it in each pass, and how far below it, in the first frame, which a page shows while it comes (`DeinterlacingFilter`). -/
def fillOf (pass : Nat) : Nat × Nat := match pass with | 0 => (3, 4) | 1 => (1, 2) | 2 => (0, 1) | _ => (0, 0)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L208-L264
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/SurfaceFilters.h#L207-L458
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/imgFrame.cpp#L97-L117
/-- The values of a frame laid into a picture, row by row as they come. `below?` is the canvas that the frame before it leaves. `isStill` is for the first frame by itself, as an element has it, whose picture is white at first when it can't let anything through. -/
def drawn (out : Read) (f : Frame) (own : Values) (below? : Option Picture) (isFirst isStill : Bool) : Picture :=
  let (width, height) := (out.width, out.height)
  let memory := blank width height (if isStill && f.control.transparent.isNone && !(width = 1 && height = 1) && covers f width height then 0xffffffff else 0)
  let canvas := below?.getD (blank width height)
  let visible := seen out f
  -- Each pass begins with the topmost row of the frame once more and puts the canvas there. When the frame has one row, nothing comes behind that.
  if visible = 0 || !isStill && f.isInterlaced && f.height = 1 && f.width ≤ own.values.size then canvas else
    let order := orderOf f.height f.isInterlaced
    let count := min order.size (own.values.size / f.width)
    -- Which row of values each row of the frame has by now.
    let rows : Array (Option Nat) := count.fold (init := .replicate f.height none) fun k _ rows =>
      let (pass, y) := order.getD k (0, 0)
      let (above, under) := if f.isInterlaced && isFirst then fillOf pass else (0, 0)
      let start := y - above
      (min f.height (y + under + 1) - start).fold (init := rows) fun n _ rows => rows.set! (start + n) (some k)
    -- Where the next row comes, and whether the passes before it have been everywhere.
    let (pass, y) := order.getD count (4, f.height)
    let next := if f.isInterlaced && isFirst then y - (fillOf pass).1 else y
    let isFirstPass := pass = 0
    -- Rows above the frame are there from the first moment, and those below it when its last row is.
    let isThrough := visible ≤ next
    let edge := f.y + next
    let start : Picture := { canvas with pixels := Array.ofFn fun i : Fin (width * height) =>
      let y := i / width
      if isThrough || !isFirstPass || y < edge || y = edge && !isStill then canvas.pixels[i]?.getD 0 else memory.pixels[i]?.getD 0 }
    let one (p : Picture) (y k count : Nat) : Picture := (min count (width - f.x)).fold (init := p) fun x _ p =>
      let c := f.colors[byteAt own.values (k * f.width + x)]?.getD 0xffffffff
      if c = 0 && below?.isSome then p else put p (f.x + x) (f.y + y) c
    let p := visible.fold (init := start) fun y _ p =>
      if !isThrough && (next < y && isFirstPass || y = next && !(isStill && !isFirstPass)) then p else (rows.getD y none).elim p fun k => one p y k f.width
    -- A row that isn't whole is only seen where its pixels go straight to the picture.
    if f.isInterlaced || below?.isSome || width < f.x + f.width || isThrough then p else one p next count (own.values.size - count * f.width)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/SurfaceFilters.h#L490-L888
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/Decoder.cpp#L338-L429
/-- The frames of a file, each on the last one before it that isn't taken back (`BlendAnimationFilter`). -/
def frames (out : Read) : List (Frame × Picture) :=
  let go := out.frames.toList.foldl (init := (([] : List (Frame × Picture)), (none : Option (Frame × Picture)))) fun (done, before?) (f, own) =>
    let below? := before?.bind fun (b, p) => if b.control.disposal = .clear then (if covers b out.width out.height then none else some (cleared p b)) else some p
    let p := drawn out f own below? done.isEmpty false
    ((f, p) :: done, if f.control.disposal = .previous then before? else some (f, p))
  go.1.reverse

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L104-L140
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsGIFDecoder2.cpp#L267-L321
/-- What a page has of a file. A frame can be undone by nothing but another one, and an element has the first one by itself. -/
def film? (data : ByteArray) : Option Film := (read? data).map fun out =>
  let empty := blank out.width out.height
  let first := (out.frames[0]?.map fun (f, own) => drawn out f own none true true).getD empty
  { still := if out.hasFailed then empty else first, frames := (frames out).map fun (f, p) => { picture? := some p, milliseconds := least f.control.delay }, plays := playsOf out.loops (some 1) }

end Images.Gif.Browser.Firefox
