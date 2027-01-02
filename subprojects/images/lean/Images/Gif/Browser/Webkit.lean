/- Ported from WebKit, and under its licenses, which are in `spec-data/webkit/2413/LICENSE.md`. -/
import Images.Gif.Browser.Blocks

/-!
# What WebKit makes of a GIF file (spec 066 FR2, FR9, FR12, FR15)

WebKit at 89ba57fa has `GIFImageReader.cpp` and `GIFImageDecoder.cpp`. Only whole sub-blocks and whole rows count, and a wrong code ends the file.
-/

namespace Images.Gif.Browser.Webkit

open Images.Bmp (Picture argb)
open Images.Browser (Film fits blank least)

structure State where
  out : Read
  /-- The size of the screen, which grows with the images. That of the picture is the one from the first image. -/
  (width height : Nat)
  /-- The control of the next image. -/
  control : Control := {}

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageReader.cpp#L208-L353
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageReader.cpp#L803-L840
/-- The values of an image by its whole sub-blocks. -/
def valuesOf (f : Frame) : Values :=
  let area := f.width * f.height
  let own := Compression.Lzw.expand (f.codeSize?.getD 0) (f.blocks.foldl (· ++ ·) .empty) {} .webkit #[] (some area)
  { values := own.output, isWrong := own.output.size < area && match own.ended with | .needsInput => false | _ => true }

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageReader.cpp#L629-L655
/-- How often a file is played, by the sub-blocks behind the identifier, and the place behind them. What nobody knows is an error, and a sub-block that isn't all there ends the file. -/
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

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageReader.cpp#L399-L788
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

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ScalableImageDecoder.cpp#L133-L178
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageReader.cpp#L358-L394
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageReader.cpp#L436-L488
/-- A file up to its first image, or to its end without any. -/
def read? (data : ByteArray) : Option Read := do
  let bits := byteAt data 10
  let count := if 128 ≤ bits then 2 ^ (bits % 8 + 1) else 0
  let isOld := data.extract 0 6 = "GIF87a".toUTF8
  guard (isOld || data.extract 0 6 = "GIF89a".toUTF8)
  -- A file of fewer bytes than the longest signature of a format isn't looked at (`ScalableImageDecoder::create`).
  guard (14 ≤ data.size)
  let (width, height) := (wordAt data 6, wordAt data 8)
  -- The screen has to fit, also where the first image says another size (`GIFGlobalHeader`).
  guard (fits width height)
  let start : State := { out := { width, height }, width, height }
  let out ← if has data 13 (3 * count) then blocks data isOld (colorsAt data 13 count 0) (data.size + 1) (13 + 3 * count) start else some start.out
  guard (out.width ≠ 0 && out.height ≠ 0 && fits out.width out.height)
  return out

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageReader.cpp#L106-L203
/-- How far above a row it is drawn, and in how many rows more, in the first frame (`outputRow`). -/
def fillOf (pass : Nat) : Nat × Nat := match pass with | 0 => (3, 7) | 1 => (1, 3) | 2 => (0, 1) | _ => (0, 0)

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageDecoder.cpp#L214-L272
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

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageDecoder.cpp#L100-L134
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageDecoder.cpp#L274-L443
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

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/gif/GIFImageDecoder.cpp#L67-L98
/-- What a page has of a file. -/
def film? (data : ByteArray) : Option Film := (read? data).map fun out =>
  let all := frames out
  { still := (all.head?.bind (·.2)).getD (blank out.width out.height), frames := all.map fun (f, p) => { picture? := p, milliseconds := least f.control.delay }, plays := playsOf out.loops (some 1) }

end Images.Gif.Browser.Webkit
