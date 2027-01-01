/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. What is for Chromium and for WebKit is ported from their own files, and is under the notices in `spec-data/wuffs/0.3.3/`, `spec-data/skia/m159/`, `spec-data/chromium/159.0.8154.112/` and `spec-data/webkit/2413/`, which say what is from where. -/
import Compression.Lzw.Expand
import Images.Gif.Decode
import Images.Png.Browser.Frames

/-!
# What browsers make of GIF files (spec 066 FR2, FR9, FR12, FR15)

GIF89a says what a file is and leaves open what becomes of one that isn't as it says, and nearly no file has the screen, the background and the codes that it asks for. Here is what the readers of the pinned browsers do, by their sources:

* Chromium 159.0.8154.112: Wuffs 0.3.3 (`std/gif/decode_gif.wuffs`, `std/lzw/decode_lzw.wuffs`) behind Skia's `SkWuffsCodec.cpp`, `SkCodec.cpp` and Blink's `skia_image_decoder_base.cc`. A frame whose codes are wrong or too few fails, and with it those that begin with what it shows;
* Firefox 162.0.2: `nsGIFDecoder2.cpp`, `Decoder.cpp` and `SurfaceFilters.h`. A frame ends where its data end, and a wrong code ends the file;
* WebKit at 89ba57fa: `GIFImageReader.cpp` and `GIFImageDecoder.cpp`. Only whole sub-blocks and whole rows count, and a wrong code ends the file.

None of them has the background color, the texts, the shape of the pixels or the wait for the user that GIF89a describes, and all three play a file as often as an extension says that Netscape made up.
-/

namespace Images.Gif.Browser

open Images.Bmp (Picture argb)
open Images.Png.Browser (Profile Film Shown)
open Compression (Lzw.Rules Lzw.Table)

/-! ## Bytes -/

def byteAt (data : ByteArray) (i : Nat) : Nat := (data[i]?.getD 0).toNat
def wordAt (data : ByteArray) (i : Nat) : Nat := byteAt data i + 256 * byteAt data (i + 1)

/-- Whether `n` bytes from byte `i` on are there. -/
def has (data : ByteArray) (i n : Nat) : Bool := i + n ≤ data.size

/-- Some sub-blocks: those that are all there, what there is of another one where the file ends, and the place behind the one without data that ends them, if that is there. -/
structure Pieces where
  whole : Array ByteArray := #[]
  rest : ByteArray := .empty
  next? : Option Nat := none

/-- All of their bytes. -/
def Pieces.blocks (p : Pieces) : Array ByteArray := if p.rest.isEmpty then p.whole else p.whole.push p.rest

/-- The sub-blocks from byte `i` on, behind `whole`. -/
def pieces (data : ByteArray) : (fuel i : Nat) → (whole : Array ByteArray) → Pieces
  | 0, _, whole => { whole }
  | fuel + 1, i, whole =>
    if !has data i 1 then { whole } else
      let size := byteAt data i
      if size = 0 then { whole, next? := some (i + 1) }
      else if has data (i + 1) size then pieces data fuel (i + 1 + size) (whole.push (data.extract (i + 1) (i + 1 + size)))
      else { whole, rest := data.extract (i + 1) data.size }

/-- The place behind some sub-blocks. -/
def behind (data : ByteArray) (i : Nat) : Option Nat := (pieces data (data.size - i + 1) i #[]).next?

/-- Whether the identifier of an application is one of the two that say how often a file is played. -/
def isLooping (data : ByteArray) (i : Nat) : Bool := loopers.contains (data.extract i (i + 11))

/-! ## Frames -/

/-- What happens to a frame when the next one comes. -/
inductive Disposal where
  | keep
  | clear
  | previous
deriving Repr, DecidableEq, Inhabited

/-- What the control in front of an image says: the transparent index, if there is one, the index that stands in its place, how the frame is taken away, and the delay in milliseconds. -/
structure Control where
  transparent : Option Nat := none
  index : Nat := 0
  disposal : Disposal := .keep
  delay : Nat := 0
deriving Repr, Inhabited

/-- An image as a browser has it: its place on the canvas, its colors by their indices, and its codes as far as they are there. -/
structure Frame where
  (x y width height : Nat)
  isInterlaced : Bool := false
  control : Control := {}
  colors : Array UInt32 := #[]
  /-- None where the file ends in front of it. -/
  codeSize? : Option Nat := none
  blocks : Array ByteArray := #[]
  /-- Whether the sub-blocks come to their end. -/
  isEnded : Bool := false
deriving Inhabited

/-- The values of an image, and how its codes end. -/
structure Values where
  values : ByteArray := .empty
  /-- Whether the End code or one that is wrong came before all pixels did. -/
  isWrong : Bool := false
deriving Inhabited

/-- The colors of a table in the file, and `rest` for the indices up to 255 that it doesn't have. -/
def colorsAt (data : ByteArray) (i count : Nat) (rest : UInt32) : Array UInt32 :=
  .ofFn fun k : Fin 256 => if k < count then argb 255 (data[i + 3 * k.val]?.getD 0) (data[i + 3 * k.val + 1]?.getD 0) (data[i + 3 * k.val + 2]?.getD 0) else rest

/-- The rows of an image in the order in which they come, each with its pass, 0 to 3 (GIF89a, appendix E). -/
def orderOf (height : Nat) (isInterlaced : Bool) : Array (Nat × Nat) :=
  if !isInterlaced then (Array.range height).map fun y => (0, y)
  else #[(0, 0, 8), (1, 4, 8), (2, 2, 4), (3, 1, 2)].flatMap fun (pass, first, step) => (Array.range ((height - first + step - 1) / step)).map fun k => (pass, first + k * step)

/-- What a file is for a browser. -/
structure Read where
  width : Nat
  height : Nat
  frames : Array (Frame × Values) := #[]
  /-- How often it is played by the last extension that says so, 0 for without end. -/
  loops : Option Nat := none
  /-- Whether the first image has said how large the picture is. -/
  isSized : Bool := false
  /-- Whether the reader has given the file up with an error, and not only come to its end. -/
  hasFailed : Bool := false
deriving Inhabited

/-- Whether a browser has room for a picture: each of them has 32 bits for a pixel and at most 2 GB. -/
def fits (width height : Nat) : Bool := width * height < 2 ^ 29

/-- A picture of one color, which has no pixels where there is no room for them. -/
def blank (width height : Nat) (color : UInt32 := 0) : Picture := { width, height, pixels := .replicate (if fits width height then width * height else 0) color }

/-- A picture with a pixel changed, if that lies in it. -/
@[inline] def put (p : Picture) (x y : Nat) (color : UInt32) : Picture := if x < p.width && y < p.height then { p with pixels := p.pixels.set! (y * p.width + x) color } else p

/-- A picture without what it has in the place of a frame. -/
def cleared (p : Picture) (f : Frame) : Picture :=
  (min f.height (p.height - f.y)).fold (init := p) fun y _ p => (min f.width (p.width - f.x)).fold (init := p) fun x _ p => put p (f.x + x) (f.y + y) 0

/-- Whether a frame covers a picture. -/
def covers (f : Frame) (width height : Nat) : Bool := f.x = 0 && f.y = 0 && width ≤ f.width && height ≤ f.height

/-! ## Firefox -/

namespace Gecko

/-- What is known of a file while it is read. The table of codes stays from one image to the next. -/
structure State where
  out : Read
  control : Control := {}
  table : Lzw.Table := #[]

/-- How many rows of a frame are seen. -/
def seen (out : Read) (f : Frame) : Nat := if out.width ≤ f.x then 0 else min f.height (out.height - f.y)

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

/-- How far above a row the rows are filled with it in each pass, and how far below it, in the first frame, which a page shows while it comes (`DeinterlacingFilter`). -/
def fillOf (pass : Nat) : Nat × Nat := match pass with | 0 => (3, 4) | 1 => (1, 2) | 2 => (0, 1) | _ => (0, 0)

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

/-- The frames of a file, each on the last one before it that isn't taken back (`BlendAnimationFilter`). -/
def frames (out : Read) : List (Frame × Picture) :=
  let go := out.frames.toList.foldl (init := (([] : List (Frame × Picture)), (none : Option (Frame × Picture)))) fun (done, before?) (f, own) =>
    let below? := before?.bind fun (b, p) => if b.control.disposal = .clear then (if covers b out.width out.height then none else some (cleared p b)) else some p
    let p := drawn out f own below? done.isEmpty false
    ((f, p) :: done, if f.control.disposal = .previous then before? else some (f, p))
  go.1.reverse

end Gecko

/-! ## WebKit -/

namespace Webkit

structure State where
  out : Read
  /-- The size of the screen, which grows with the images. That of the picture is the one from the first image. -/
  (width height : Nat)
  /-- The control of the next image. -/
  control : Control := {}

/-- The values of an image by its whole sub-blocks. -/
def valuesOf (f : Frame) : Values :=
  let area := f.width * f.height
  let own := Compression.Lzw.expand (f.codeSize?.getD 0) (f.blocks.foldl (· ++ ·) .empty) {} .webkit #[] (some area)
  { values := own.output, isWrong := own.output.size < area && match own.ended with | .needsInput => false | _ => true }

/-- The same as `Gecko.loops`. What is wrong there is wrong here, and a sub-block that isn't all there ends the file. -/
def loops := Gecko.loops

/-- The blocks from byte `i` on (`parse`). None for an error, with which nothing of the file is left. -/
def blocks (data : ByteArray) (isOld : Bool) (colors : Array UInt32) : (fuel i : Nat) → State → Option Read
  | 0, _, s => some s.out
  | fuel + 1, i, s =>
    let isFirst := s.out.frames.isEmpty
    let next (j : Option Nat) (s : State) : Option Read := j.elim (some s.out) fun j => blocks data isOld colors fuel j s
    if !has data i 1 then some s.out else match byteAt data i with
    | 0x21 =>
      let (label, size) := (byteAt data (i + 1), byteAt data (i + 2))
      if !has data i 3 then some s.out
      else if label = 0xf9 then
        let size := max size 4
        if !has data (i + 3) size then some s.out else
          let bits := byteAt data (i + 3)
          let index := byteAt data (i + 6)
          -- A number that nobody knows leaves what an earlier control has said.
          let disposal := match bits / 4 % 8 with | 0 | 1 => Disposal.keep | 2 => .clear | 3 | 4 => .previous | _ => s.control.disposal
          next (behind data (i + 3 + size)) { s with control := { transparent := if bits % 2 = 1 then some index else none, index, disposal, delay := 10 * wordAt data (i + 4) } }
      else if label = 0xff && size = 11 && has data (i + 3) 11 && isLooping data (i + 3) then
        let (own, place) := loops data (data.size + 1) (i + 14) s.out.loops
        let s := { s with out := { s.out with loops := own } }
        match place with
        | .ok j => blocks data isOld colors fuel j s
        | .error isWrong => if isWrong then none else some s.out
      else next (behind data (i + 2)) s
    | 0x2c =>
      if !has data (i + 1) 9 then some s.out else
        let (x, y, width, height, bits) := (wordAt data (i + 1), wordAt data (i + 3), wordAt data (i + 5), wordAt data (i + 7), byteAt data (i + 9))
        let isMoved := isFirst && (s.height < height || s.width < width || isOld)
        let s := if isMoved then { s with width, height, out := { s.out with width, height } } else s
        -- It reads this descriptor twice, first for the size. The second time the screen is large enough, and only the version speaks for another place.
        let (x, y) := if isFirst && isOld then (0, 0) else (x, y)
        let (width, height) := if width = 0 || height = 0 then (s.width, s.height) else (width, height)
        if width = 0 || height = 0 then none else
          let count := if 128 ≤ bits then 2 ^ (bits % 8 + 1) else 0
          let table := if 128 ≤ bits then colorsAt data (i + 10) count 0 else colors
          let f : Frame := { x, y, width, height, isInterlaced := bits / 64 % 2 = 1, control := s.control, colors := table }
          let j := i + 10 + 3 * count
          let push (f : Frame) : State := { s with width := max s.width width, height := max s.height height, control := {}, out := { s.out with frames := s.out.frames.push (f, {}) } }
          if !has data j 1 then some (push f).out else
            -- A sub-block that isn't all there is as good as none.
            let own := pieces data (data.size - j) (j + 1) #[]
            next own.next? (push { f with codeSize? := some (byteAt data j), blocks := own.whole, isEnded := own.next?.isSome })
    | _ => some s.out

def read? (data : ByteArray) : Option Read := do
  let bits := byteAt data 10
  let count := if 128 ≤ bits then 2 ^ (bits % 8 + 1) else 0
  let isOld := data.extract 0 6 = "GIF87a".toUTF8
  guard (isOld || data.extract 0 6 = "GIF89a".toUTF8)
  -- Not yet: from how many bytes on does a file that has a header and no image show anything (`naturalWidth` of files of 13, 14 and a few more bytes)? Here it does as soon as its header is whole.
  guard (has data 0 13)
  let (width, height) := (wordAt data 6, wordAt data 8)
  let start : State := { out := { width, height }, width, height }
  let out ← if has data 13 (3 * count) then blocks data isOld (colorsAt data 13 count 0) (data.size + 1) (13 + 3 * count) start else some start.out
  guard (out.width ≠ 0 && out.height ≠ 0 && fits out.width out.height)
  return out

/-- How far above a row it is drawn, and in how many rows more, in the first frame (`outputRow`). -/
def fillOf (pass : Nat) : Nat × Nat := match pass with | 0 => (3, 7) | 1 => (1, 3) | 2 => (0, 1) | _ => (0, 0)

/-- The rows of a frame that are whole, laid on a canvas. -/
def drawn (canvas : Picture) (f : Frame) (own : Values) (isFirst : Bool) : Picture :=
  let order := orderOf f.height f.isInterlaced
  (min order.size (own.values.size / f.width)).fold (init := canvas) fun k _ p =>
    let (pass, y) := order.getD k (0, 0)
    let isFilled := isFirst && f.isInterlaced && pass < 3
    let (above, more) := if isFilled then fillOf pass else (0, 0)
    -- Where the first of them lies above the image there are as many fewer.
    let last := y + more - above
    let last := if isFilled && last ≤ f.height - 1 && f.height - 1 - last ≤ above then f.height - 1 else min last (f.height - 1)
    -- A row is drawn once and then copied, with what was there where it has no color.
    let isWritten := isFirst && f.isInterlaced && 0 < pass
    let (top, first) := (y - above, f.y + (y - above))
    if p.height ≤ first || p.width ≤ f.x then p else
      let p := (min f.width (p.width - f.x)).fold (init := p) fun x _ p =>
        let v := byteAt own.values (k * f.width + x)
        let c := f.colors[v]?.getD 0
        if c = 0 || f.control.transparent = some v then (if isWritten then put p (f.x + x) first 0 else p) else put p (f.x + x) first c
      (last - top).fold (init := p) fun n _ p => (min f.width (p.width - f.x)).fold (init := p) fun x _ p => put p (f.x + x) (first + n + 1) (p.pixels[first * p.width + f.x + x]?.getD 0)

/-- The frames of a file, each on the canvas that the ones before it leave (`initFrameBuffer`). A wrong code ends them, and there is no picture of those behind it. -/
def frames (out : Read) : List (Frame × Option Picture) :=
  let go := out.frames.foldl (init := ((#[] : Array (Frame × Option Picture)), true)) fun (done, isOpen) (f, _) =>
    if !isOpen then (done.push (f, none), false) else
      let n := done.size
      let before? := ((List.range n).reverse.find? fun i => i = 0 || (done[i]?.getD default).1.control.disposal ≠ .previous).bind fun i => done[i]?.map fun own => (i, own)
      let canvas := match before? with
        | none => blank out.width out.height
        | some (i, b, p?) =>
          let p := p?.getD (blank out.width out.height)
          if b.control.disposal = .keep then p else if i = 0 || covers b out.width out.height then blank out.width out.height else cleared p b
      let isReadable := f.codeSize?.any (· < 12)
      let own := if isReadable then valuesOf f else { isWrong := f.codeSize?.isSome }
      let isSeen := isReadable && (!own.values.isEmpty || f.isEnded)
      (done.push (f, if isSeen || n = 0 then some (drawn canvas f own (n = 0)) else none), !own.isWrong && f.isEnded)
  go.1.toList

end Webkit

/-! ## Chromium -/

namespace Wuffs

structure State where
  out : Read
  control : Control := {}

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
        let isCount := byteAt data (i + 2) = 11 && isLooping data (i + 3) && has data (i + 14) 5 && byteAt data (i + 14) = 3 && byteAt data (i + 15) = 1
        next (behind data (i + 2)) (if isCount then { s with out := { s.out with loops := some (wordAt data (i + 16)) } } else s)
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

/-- The values of a frame laid on a canvas, as many as there are, and whether the frame is whole. -/
def drawn (canvas : Picture) (f : Frame) (isFirst isOver : Bool) : Picture × Bool :=
  if f.width = 0 || f.height = 0 then (canvas, f.isEnded && f.codeSize?.any (· ≤ 8)) else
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

/-- The part of a frame that is on the canvas, as the control of a PNG frame, whose order of frames Skia has for both (`setAlphaAndRequiredFrame`). One that lets nothing through doesn't need what is below it. -/
def asControl (out : Read) (f : Frame) : Images.Gen.Png.fcTL :=
  let (x, y) := (min f.x out.width, min f.y out.height)
  { sequence_number := 0, width := min (f.x + f.width) out.width - x, height := min (f.y + f.height) out.height - y, x_offset := x, y_offset := y, delay_num := 0, delay_den := 0,
    dispose_op := match f.control.disposal with | .keep => 0 | .clear => 1 | .previous => 2, blend_op := if f.control.transparent.isSome then 1 else 0 }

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

end Wuffs

/-! ## Pages -/

/-- What a page has of a file: the picture that an element gives a canvas, its frames with their times, and how often they are played. None for a file that isn't shown. -/
def film? (profile : Profile) (data : ByteArray) : Option Film :=
  let plays (loops : Option Nat) (none_ : Option Nat) : Option Nat := match loops with | none => none_ | some 0 => none | some n => some (n + 1)
  let least (delay : Nat) : Nat := if delay < 11 then 100 else delay
  match profile with
  | .chromium => (Wuffs.read? data).map fun out =>
    let (all, still) := Wuffs.frames out
    { still, frames := all.map fun (f, p) => { picture? := p, milliseconds := f.control.delay }, plays := plays out.loops (if 1 < all.length then some 1 else none) }
  | .firefox => (Gecko.read? data).map fun out =>
    let first := (out.frames[0]?.map fun (f, own) => Gecko.drawn out f own none true true).getD (blank out.width out.height)
    { still := if out.hasFailed then blank out.width out.height else first,
      frames := (Gecko.frames out).map fun (f, p) => { picture? := some p, milliseconds := least f.control.delay }, plays := plays out.loops (some 1) }
  | .webkit => (Webkit.read? data).map fun out =>
    let all := Webkit.frames out
    { still := (all.head?.bind (·.2)).getD (blank out.width out.height), frames := all.map fun (f, p) => { picture? := p, milliseconds := least f.control.delay }, plays := plays out.loops (some 1) }

end Images.Gif.Browser
