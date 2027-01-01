import Images.Bmp.Inside
import Images.Png.Animation
import Images.Png.Browser.Color
import Images.Png.Browser.Inflate
import Raster.Bitmap

/-!
# What browsers make of PNG files (spec 066 FR9, FR15)

PNG 3 leaves much of this to who reads: what becomes of a file that is damaged or cut (§13.1), how 16 bits become 8 (§13.12), and how exactly the numbers become colors (§13.13). Here is what the readers of the pinned browsers do, by their
sources, and as they were seen to do with 616 files of five projects:

* Chromium 159.0.8154.112: the crate `png` 0.18.1 (`decoder/stream.rs`, `decoder/mod.rs`, `decoder/unfiltering_buffer.rs`) with `fdeflate`, behind Skia's `SkPngRustCodec.cpp`, `SkPngCodecBase.cpp` and Blink's `skia_image_decoder_base.cc`;
* Firefox 162.0.2: libpng 1.6.59 with its frames (`pngpread.c`, `pngrutil.c`, `pngrtran.c`), behind `nsPNGDecoder.cpp` and `SurfaceFilters.h`;
* WebKit at 89ba57fa: the libpng of the system, 1.6.40 here, behind `PNGImageDecoder.cpp`.

What a file says with an ICC profile isn't here yet: such a picture has the colors of a file without one.
-/

namespace Images.Png.Browser

open Images.Gen.Png
open Images.Bmp (Picture argb)

/-- Which browser reads. -/
inductive Profile where
  | chromium
  | firefox
  | webkit
deriving Repr, DecidableEq, Inhabited

/-! ## Chunks -/

/-- A chunk as it stands in the file. -/
structure Found where
  type : ByteArray
  /-- What of its data is there. -/
  data : ByteArray
  /-- How many bytes the file says that they are. -/
  length : Nat
  /-- Whether the sum behind them is there, and right. -/
  isWhole : Bool
  isRight : Bool
deriving Inhabited

def nameOf (type : ByteArray) : String := String.ofList (type.toList.map fun b => Char.ofNat b.toNat)

/-- The chunks from a byte on, up to the one that the file ends in. -/
def chunksFrom (data : ByteArray) : (fuel i : Nat) → (out : Array Found) → Array Found
  | 0, _, out => out
  | fuel + 1, i, out =>
    if data.size < i + 8 then out else
      let length := Raster.bigEndian data i 4
      let type := data.extract (i + 4) (i + 8)
      let own := data.extract (i + 8) (i + 8 + length)
      let isWhole := i + 12 + length ≤ data.size
      let out := out.push { type, data := own, length, isWhole, isRight := isWhole && crcOf type own = Raster.bigEndian data (i + 8 + length) 4 }
      if isWhole then chunksFrom data fuel (i + 12 + length) out else out

/-- What a file says of its colors, and what a reader keeps of it. Numbers are those of the chunks. -/
structure Said where
  header : Header
  palette : Option (Array (UInt8 × UInt8 × UInt8)) := none
  /-- The bytes of `tRNS`. -/
  clear : Option ByteArray := none
  significant : Option ByteArray := none
  gamma : Option Nat := none
  /-- x and y of white, red, green and blue. -/
  points : Option (Array Nat) := none
  isSrgb : Bool := false
  /-- The four bytes of `cICP`. -/
  codes : Option ByteArray := none
  hasProfile : Bool := false
  exif : Option ByteArray := none
  /-- How many frames and plays `acTL` has. -/
  animation : Option (Nat × Nat) := none
  /-- The frame that the image data are, if they are one. -/
  first : Option fcTL := none

/-- Why a reader gives a file up. -/
inductive Stop where
  /-- Before it knows a size. -/
  | refused
  /-- With a size, but nothing to show. -/
  | empty (width height : Nat)
deriving Repr, DecidableEq, Inhabited

def byteAt (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

/-- The header of a chunk `IHDR`, if this can be one. -/
def headerFrom (data : ByteArray) : Option Header := do
  let (x, _) ← IHDR.layout.read data 0 data.size
  headerOf x

def controlFrom (data : ByteArray) : Option fcTL := (fcTL.layout.read data 0 data.size).map (·.1)

/-- The colors of a palette, as many as there are whole ones. -/
def colorsFrom (data : ByteArray) (most : Nat := 256) : Array (UInt8 × UInt8 × UInt8) :=
  (Array.range (min most (data.size / 3))).map fun i => (data[3 * i]?.getD 0, data[3 * i + 1]?.getD 0, data[3 * i + 2]?.getD 0)

def numbersFrom (data : ByteArray) : Array Nat := (Array.range (data.size / 4)).map fun i => Raster.bigEndian data (4 * i) 4

/-- Whether a type has letters only: of `A` to `Z` and `a` to `z`. -/
def hasLetters (type : ByteArray) : Bool := type.toList.all fun b => 65 ≤ b && b ≤ 90 || 97 ≤ b && b ≤ 122
def isCritical (type : ByteArray) : Bool := byteAt type 0 / 32 % 2 = 0

/-- How many bytes the numbers in `sBIT` are, and how large each can be. -/
def significantOf (h : Header) : Nat × Nat := if h.type = .indexedColor then (3, 8) else (h.channels, h.bitDepth)
def isSignificant (h : Header) (data : ByteArray) : Bool :=
  let (count, most) := significantOf h
  data.size = count && data.toList.all fun b => 0 < b && b.toNat ≤ most

/-! ## The crate `png` -/

/-- Whether a frame lies in its image: `Info::validate`. -/
def isInside (h : Header) (c : fcTL) : Bool := 0 < c.width && 0 < c.height && c.x_offset + c.width ≤ h.width && c.y_offset + c.height ≤ h.height

/-- What the crate does with the chunks in front of some image data: an error, or what it knows then and where it is. The chunks with text are passed over. `next` is the number that the next chunk of the animation has. -/
structure Crate where
  said : Said
  next : Nat := 0
  hasFrames : Bool := false
  /-- Whether image data have been there. -/
  isBehind : Bool := false
  hasProfile : Bool := false

/-- One chunk that isn't the header or image data; none for an error. -/
def Crate.chunk (own : Crate) (c : Found) : Option Crate := do
  let name := nameOf c.type
  let s := own.said
  let h := s.header
  let keep (said : Said) : Option Crate := some { own with said }
  let isIn (least most : Nat) : Bool := least ≤ c.length && c.length ≤ most
  -- A length is looked at before the data, and the sum behind them.
  if name = "IHDR" then none
  if name = "PLTE" && !isIn 3 768 || name = "IEND" && !isIn 0 0 || name = "fcTL" && !isIn 26 26 then none
  if isCritical c.type && !["PLTE", "IEND"].contains name then none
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
  | "iCCP" => if isEarly && !own.hasProfile then some { own with hasProfile := true, said := { s with hasProfile := true } } else some own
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

/-- Compressed data that stand in chunks beside each other: what was collected, which chunk comes behind them, and whether an error ends them (a wrong sum, or an end of the file). -/
structure Run where
  data : ByteArray := .empty
  /-- The same as it stands in each of them. -/
  chunks : List ByteArray := []
  next : Nat
  /-- The chunk whose sum is wrong, or that the file ends in, and how many bytes came before it. -/
  broken : Option Nat := none
  isCut : Bool := false
deriving Inhabited

/-- The chunks `IDAT` from one on. -/
def imageRun (chunks : Array Found) : (fuel i : Nat) → (out : Run) → Run
  | 0, _, out => out
  | fuel + 1, i, out => match chunks[i]? with
    | none => { out with isCut := true }
    | some c =>
      if nameOf c.type ≠ "IDAT" then { out with next := i } else
        let own := { out with data := out.data ++ c.data, chunks := out.chunks ++ [c.data], next := i + 1 }
        if c.isRight then imageRun chunks fuel (i + 1) own
        else { own with broken := some own.data.size, isCut := !c.isWhole }

/-! ## Rows -/

/-- A reduced image as it is read, which has at least one pixel. -/
structure Lines where
  pass : Pass
  rows : Nat
  /-- How many pixels each has, and how many bytes without that of its filter. -/
  pixels : Nat
  bytes : Nat
deriving Inhabited

def linesOf (h : Header) : List Lines :=
  (h.passes.map fun p => let r := h.reduced p; { pass := p, rows := r.rows, pixels := p.width h.width, bytes := r.rowBytes }).filter (0 < ·.rows)

/-- How many lines each pass has, and how many bytes each of them with that of its filter. -/
def sizesOf (h : Header) : List (Nat × Nat) := (linesOf h).map fun one => (one.rows, one.bytes + 1)

/-- The lines of an image as they were, as many as `size` of the filtered bytes have, and how many these are. A filter that isn't one ends them. -/
def unfilter (pixelBytes : Nat) (data : ByteArray) (size : Nat) : (all : List Lines) → (at_ done : Nat) → (out : ByteArray) → ByteArray × Nat
  | [], _, done, out => (out, done)
  | one :: more, at_, done, out =>
    let here := min one.rows ((size - at_) / (one.bytes + 1))
    let before := out.size
    match reconRows pixelBytes one.bytes data here true at_ out with
    | (out, .done, next) => if here = one.rows then unfilter pixelBytes data size more next (done + here) out else (out, done + here)
    | (out, _, _) => (out, done + (out.size - before) / one.bytes)

/-- How much of its output `fdeflate` has given when it finds an error: whole calls only, each of which has room for 8,192 bytes and ends with the bytes that `BufReader` has, 32,768 from the start of the file on, or with a chunk. `ends` are the
ends of the chunks in the compressed data, and `start` is the place of these in the file. -/
def givenBefore (data : ByteArray) (used size start : Nat) (ends : List Nat) : Nat :=
  let places := ends ++ ((List.range ((start + used) / 32768 + 1)).map fun k => 32768 * k - start)
  let last := places.foldl (fun best p => if p ≤ used then max best p else best) 0
  let before := if last = 0 then 0 else (Compression.Zlib.decode (data.extract 0 last) {} .zlib).output.size
  before + (size - before) / 8192 * 8192

/-- What a reader has of the filtered lines of an image: the bytes, and of how many of them the lines are given out.

All of them keep lines that came before an error, but the crate `png` gives a line only when its bytes are 32 KB behind the last ones, or when the data end: with the file, with their stream, or with all that the image needs. -/
def inflate (profile : Profile) (h : Header) (run : Run) (start : Nat) (ends : List Nat) : ByteArray × Nat :=
  if profile ≠ .chromium then let own := Libpng.rows (profile = .webkit) run.chunks (sizesOf h); (own.data, own.given) else
  let needed := h.filteredSize
  let own := Compression.Zlib.decode run.data { output := some needed } .zlib
  let size := min needed own.output.size
  let isAll := size = needed || match own.ended with | .done => true | .needsInput => run.isCut | _ => false
  if isAll then (own.output, size)
  else
    let given := match own.ended with | .needsInput => size | _ => givenBefore run.data own.used size start ends
    (own.output, given - 32768)

/-! ## Pixels -/

/-- The gamma of a file in 100,000ths as libpng 1.6.40 has it for WebKit, which takes only chunks that go together: one that contradicts another or that can't be spoils all of them. -/
structure Together where
  isSpoiled : Bool := false
  gamma : Option Nat := none
  hasGamma : Bool := false
  hasPoints : Bool := false
  isSrgb : Bool := false

/-- a · b / c, rounded: `png_muldiv`. -/
def mulDiv (a b c : Int) : Int := if c = 0 then 0 else Libpng.rounded (mkRat (a * b * c.sign) c.natAbs)

/-- Whether libpng can turn the points of `cHRM` into XYZ and back: `png_colorspace_check_xy`. -/
def arePoints (xy : Array Nat) : Bool := Id.run do
  let v (i : Nat) : Int := xy.getD i 0
  let (wx, wy, rx, ry, gx, gy, bx, b) := (v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7)
  let one : Int := 100000
  if [(rx, ry), (gx, gy), (bx, b), (wx, wy)].any (fun (x, y) => one < x || one - x < y) || wy < 5 then return false
  let denominator := mulDiv (gx - bx) (ry - b) 7 - mulDiv (gy - b) (rx - bx) 7
  let red := mulDiv wy denominator (mulDiv (gx - bx) (wy - b) 7 - mulDiv (gy - b) (wx - bx) 7)
  if red ≤ wy then return false
  let green := mulDiv wy denominator (mulDiv (ry - b) (wx - bx) 7 - mulDiv (rx - bx) (wy - b) 7)
  if green ≤ wy then return false
  let over (x : Int) : Int := Libpng.rounded (mkRat (10 ^ 10) x.natAbs)
  let blue := over wy - over red - over green
  if blue ≤ 0 then return false
  let xyz (x y : Int) (f : Int → Int) : Int × Int × Int := (f x, f y, f (one - x - y))
  let all := [xyz rx ry (mulDiv · one red), xyz gx gy (mulDiv · one green), xyz bx b (mulDiv · blue one)]
  let back (c : Int × Int × Int) : Int × Int := let d := c.1 + c.2.1 + c.2.2; (mulDiv c.1 one d, mulDiv c.2.1 one d)
  let white := all.foldl (fun (x, y, z) c => (x + c.1, y + c.2.1, z + c.2.2)) ((0, 0, 0) : Int × Int × Int)
  let near (a b : Int × Int) : Bool := (a.1 - b.1).natAbs ≤ 5 && (a.2 - b.2).natAbs ≤ 5
  return near (back (all.getD 0 default)) (rx, ry) && near (back (all.getD 1 default)) (gx, gy) && near (back (all.getD 2 default)) (bx, b) && near (back white) (wx, wy)

def Together.add (own : Together) (c : Found) : Together :=
  if own.isSpoiled then own else match nameOf c.type with
  | "gAMA" =>
    let v := Raster.bigEndian c.data 0 4
    if c.length ≠ 4 then own
    else if v < 16 || 625000000 < v || own.hasGamma then { own with isSpoiled := true }
    else if own.isSrgb && Libpng.isSignificant (mulDiv 45455 100000 v) then own
    else { own with gamma := some v, hasGamma := true }
  | "cHRM" =>
    let points := numbersFrom c.data
    -- Those of sRGB, where its chunk was before.
    let isNear := (points.toList.zip [31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000]).all fun (a, b) => a ≤ b + 100 && b ≤ a + 100
    if c.length ≠ 32 || points.any (2 ^ 31 ≤ ·) then own
    else if own.hasPoints || !arePoints points || own.isSrgb && !isNear then { own with isSpoiled := true } else { own with hasPoints := true }
  | "sRGB" => if c.length ≠ 1 then own else if own.isSrgb || 3 < byteAt c.data 0 then { own with isSpoiled := true } else { own with gamma := some 45455, isSrgb := true }
  | _ => own

/-- How a file's samples become bytes: those of 16 bits, and those of 8 to which fewer bits are expanded first. -/
structure Tones where
  wide : Nat → UInt8
  bytes : ByteArray

/-- By libpng's gamma for a file in 100,000ths. Firefox takes the nearest byte, and the others the higher one. -/
def tonesOf (profile : Profile) (gamma : Option Nat) (significant : Nat) (isWide : Bool) : Tones :=
  let plain : ByteArray := ⟨(Array.range 256).map (·.toUInt8)⟩
  let high (v : Nat) : UInt8 := if profile = .firefox then ((v * 255 + 32895) / 65536).toUInt8 else (v / 256).toUInt8
  match gamma.filter Libpng.isCorrected with
  | none => ⟨high, plain⟩
  | some gamma =>
    if isWide then let (shift, table) := Libpng.words (profile = .firefox) gamma significant; ⟨fun v => table[v >>> shift]?.getD 0, plain⟩
    else ⟨high, Libpng.bytes gamma⟩

/-- The color of pixel `k` of a line that begins at a byte. -/
def pixelOf (profile : Profile) (s : Said) (tones : Tones) : (lines : ByteArray) → (start k : Nat) → UInt32 :=
  let h := s.header
  let depth := h.bitDepth
  let expand := if depth < 8 then 255 / (2 ^ depth - 1) else 1
  let tone (v : Nat) : UInt8 := if depth = 16 then tones.wide v else tones.bytes[v * expand]?.getD 0
  let clear (i : Nat) : Option Nat := s.clear.map fun c =>
    let v := 256 * byteAt c (2 * i) + byteAt c (2 * i + 1)
    if profile = .chromium then v else v % 2 ^ depth
  let alpha (v : Nat) : UInt8 := if depth < 16 then v.toUInt8 else if profile = .firefox then ((v * 255 + 32895) / 65536).toUInt8 else (v / 256).toUInt8
  match h.type with
  | .greyscale => let c := clear 0; fun lines start k => let v := sampleAt depth lines start k; let t := tone v; argb (if c = some v then 0 else 255) t t t
  | .greyscaleWithAlpha => fun lines start k => let t := tone (sampleAt depth lines start (2 * k)); argb (alpha (sampleAt depth lines start (2 * k + 1))) t t t
  | .truecolor =>
    let c := [clear 0, clear 1, clear 2]
    let hasClear := s.clear.isSome
    fun lines start k =>
      let (r, g, b) := (sampleAt depth lines start (3 * k), sampleAt depth lines start (3 * k + 1), sampleAt depth lines start (3 * k + 2))
      argb (if hasClear && c == [some r, some g, some b] then 0 else 255) (tone r) (tone g) (tone b)
  | .truecolorWithAlpha => fun lines start k =>
    argb (alpha (sampleAt depth lines start (4 * k + 3))) (tone (sampleAt depth lines start (4 * k))) (tone (sampleAt depth lines start (4 * k + 1))) (tone (sampleAt depth lines start (4 * k + 2)))
  | .indexedColor =>
    let all := (s.palette.getD #[]).mapIdx fun i (r, g, b) =>
      argb ((s.clear.bind (·[i]?)).getD 255) (tones.bytes[r.toNat]?.getD 0) (tones.bytes[g.toNat]?.getD 0) (tones.bytes[b.toNat]?.getD 0)
    -- Beyond the palette Chromium has its last color, and libpng black.
    let other := if profile = .chromium then all.back?.getD 0xff000000 else 0xff000000
    fun lines start k => all[sampleAt depth lines start k]?.getD other

/-- Whether the picture of a file can have pixels that aren't opaque. -/
def Said.hasAlpha (s : Said) : Bool := s.clear.isSome || s.header.type = .greyscaleWithAlpha || s.header.type = .truecolorWithAlpha

/-! ## Pictures -/

/-- The pixels of the lines that came, each over all pixels below it and to its right that only later passes have; the others are as `ground` says. "One simple yet pleasing effect can be obtained by expanding each received pixel to fill a rectangle
covering the yet-to-be-transmitted pixel positions below and to the right of the received pixel." (PNG 3 §13.10) -/
def paint (h : Header) (pixel : Nat → Nat → UInt32) (ground : UInt32) (done : Nat) : Array UInt32 :=
  let go := (linesOf h).foldl (init := (Array.replicate (h.width * h.height) ground, 0, done)) fun (out, start, left) one =>
    let p := one.pass
    let here := min left one.rows
    let (wide, tall) := (p.columnStep - p.column, p.rowStep - p.row)
    let out := here.fold (init := out) fun y _ out => one.pixels.fold (init := out) fun x _ out =>
      let c := pixel (start + y * one.bytes) x
      let (left, top) := (p.column + x * p.columnStep, p.row + y * p.rowStep)
      if wide = 1 && tall = 1 then out.set! (top * h.width + left) c
      else (min tall (h.height - top)).fold (init := out) fun j _ out => (min wide (h.width - left)).fold (init := out) fun i _ out => out.set! ((top + j) * h.width + left + i) c
    (out, start + one.rows * one.bytes, left - here)
  go.1

/-- A color between two others, `k` of `n` parts from the first: each of its bytes without what is behind the point (`InterpolateByte`). -/
def between (a b : UInt32) (k n : Nat) : UInt32 :=
  let of (shift : UInt32) : UInt32 := ((((a >>> shift) &&& 255).toNat * (n - k) + ((b >>> shift) &&& 255).toNat * k) / n).toUInt32 <<< shift
  of 0 ||| of 8 ||| of 16 ||| of 24

/-- The rows of a pass as Firefox has them: every pixel that a row of the pass has gets its final color, and the others keep what they had. `all` is the image before it. -/
def combined (h : Header) (one : Lines) (pixel : Nat → Nat → UInt32) (start count : Nat) (all : Array UInt32) : Array UInt32 :=
  let p := one.pass
  count.fold (init := all) fun y _ all => one.pixels.fold (init := all) fun x _ all =>
    -- A pixel of an early pass is there for all those around it that only later passes have.
    let (left, top) := (p.column + x * p.columnStep, p.row + y * p.rowStep)
    let c := pixel (start + y * one.bytes) x
    (min (p.rowStep - p.row) (h.height - top)).fold (init := all) fun j _ all => (min (p.columnStep - p.column) (h.width - left)).fold (init := all) fun i _ all => all.set! ((top + j) * h.width + left + i) c

/-- `ADAM7InterpolatingFilter` in its pass `pass`, 1 to 7, on the first `count` rows of a picture: in every so many rows it takes every so many pixels as final ones, which are those that this pass and the ones before it have, and makes the others from them, across and then down.
`below` is what was there before. -/
def filtered (width height pass count : Nat) (all below : Array UInt32) : Array UInt32 :=
  let down := 2 ^ (3 - (pass - 1) / 2)
  let across := 2 ^ (3 - pass / 2)
  if count = 0 then below
  else if 7 ≤ pass then all.extract 0 (count * width) ++ below.extract (count * width) below.size
  else
    let last := (count - 1) / down * down
    let end_ := if last = (height - 1) / down * down then height else last + 1
    let row (y : Nat) : Array UInt32 := Array.ofFn fun x : Fin width =>
      let a := x.val / across * across
      let c := all[y * width + a]?.getD 0
      if x.val = a || width ≤ a + across then c else between c (all[y * width + a + across]?.getD 0) (x.val - a) across
    let rows := (Array.range (last / down + 1)).map fun k => row (k * down)
    end_.fold (init := below) fun y _ out =>
      let a := rows.getD (y / down) #[]
      let b := rows.getD (y / down + 1) a
      width.fold (init := out) fun x _ out => out.set! (y * width + x) (if y % down = 0 || last < y then a.getD x 0 else between (a.getD x 0) (b.getD x 0) (y % down) down)

/-- What Firefox shows of an interlaced image that is cut. libpng gives every row of the image in each pass, those that the pass doesn't have as they were, and the filter is put on them. But each filter that stands in front of it sets it to its first row once more when the pipe is made
(`ResetToFirstRow` in `ConfigureFilter`), and the filter takes that for the next pass: it is `ahead` passes further than libpng. -/
def interpolated (h : Header) (pixel : Nat → Nat → UInt32) (ground : UInt32) (done ahead : Nat) : Array UInt32 :=
  let (w, tall) := (h.width, h.height)
  let empty : Array UInt32 := .replicate (w * tall) ground
  -- libpng passes over those without a column.
  let passes := (h.passes.zip (List.range 7)).filter fun (p, _) => 0 < p.width w
  (passes.foldl (init := (empty, empty, 0, done, true)) fun (shown, own, start, left, isOpen) (p, k) =>
    if !isOpen then (shown, own, start, left, isOpen) else
      let one : Lines := { pass := p, rows := (h.reduced p).rows, pixels := p.width w, bytes := (h.reduced p).rowBytes }
      let here := min left one.rows
      let own := combined h one pixel start here own
      let count := if here = one.rows then tall else min tall (p.row + here * p.rowStep)
      (filtered w tall (min 7 (k + 1 + ahead)) count own shown, own, start + one.rows * one.bytes, left - here, here = one.rows)).1

/-- A color multiplied by its alpha, and back, as Firefox does it (`PremultiplyChunkFallback`, `UnpremultiplyChunkFallback` in `Swizzle.cpp`). -/
def multiplied (c : UInt32) : UInt32 :=
  let a := c >>> 24
  let of (shift : UInt32) : UInt8 := let v := (c >>> shift &&& 255) * a + 128; ((v + v >>> 8) >>> 8).toUInt8
  argb a.toUInt8 (of 16) (of 8) (of 0)
def divided (c : UInt32) : UInt32 :=
  let a := c >>> 24
  if a = 0 then 0 else
    let of (shift : UInt32) : UInt8 := (((c >>> shift &&& 255) * (0xFF00FF / a) + 0x8000) >>> 16).toUInt8
    argb a.toUInt8 (of 16) (of 8) (of 0)
/-- And back as the canvas of Chromium and WebKit has it: the nearest color by numbers of 32 bits, and the even one of two. -/
def raised (c : UInt32) : UInt32 :=
  let a := c >>> 24
  if a = 0 then 0 else if a = 255 then c else
    let over : Float32 := 1 / (a.toFloat32 * (1 / 255))
    let of (shift : UInt32) : UInt8 := Skia.toByte ((c >>> shift &&& 255).toFloat32 * (1 / 255) * over)
    argb a.toUInt8 (of 16) (of 8) (of 0)

/-- The colors of a picture with another gamma, and with other primaries, in sRGB. What an `iCCP` or a `cICP` says isn't here yet. -/
def Said.convert? (s : Said) (profile : Profile) : Option (UInt32 → UInt32) :=
  let of (f : UInt8 → UInt8 → UInt8 → UInt8 → UInt8 × UInt8 × UInt8) (c : UInt32) : UInt32 :=
    let (r, g, b) := f (c >>> 16).toUInt8 (c >>> 8).toUInt8 c.toUInt8 (c >>> 24).toUInt8
    argb (c >>> 24).toUInt8 r g b
  match profile with
  | .webkit => none
  | .firefox =>
    if s.isSrgb then none else do
      let points ← s.points
      let gamma ← s.gamma
      let signed (v : Nat) : Int := if v < 2 ^ 31 then v else (v : Int) - 2 ^ 32
      let xy := [2, 3, 4, 5, 6, 7, 0, 1].toArray.map fun i => 0.00001 * Float.ofInt (signed (points.getD i 0))
      let convert ← Qcms.convert? xy (if gamma = 0 then 0 else 0.00001 * gamma.toFloat)
      return of fun r g b _ => convert r g b
  | .chromium =>
    if s.isSrgb then none else do
      let gamma := 0.00001 * (← s.gamma).toFloat32
      let space ← match s.points with
        | none =>
          let v := gamma * 2.2
          if 0.95 < v && v < 1.05 then none else Skia.Space.ofGamma? gamma Skia.srgbToXyz
        | some points => (Skia.toXyz? ([2, 3, 4, 5, 6, 7, 0, 1].toArray.map fun i => 0.00001 * (points.getD i 0).toFloat32)).bind (Skia.Space.ofGamma? gamma)
      return of (space.convert !s.hasAlpha)

/-- The same for the many pixels of a picture, which have few colors more often than not: the last ones are kept. -/
def converted (f : UInt32 → UInt32) (all : Array UInt32) : Array UInt32 :=
  (all.foldl (init := (Array.emptyWithCapacity all.size, (Array.replicate 1024 ((0 : UInt32), (0 : UInt32), false)))) fun (out, known) c =>
    let i := ((c * 2654435761) >>> 22).toNat
    match known.getD i (0, 0, false) with
    | (a, b, isThere) => if isThere && a == c then (out.push b, known) else let b := f c; (out.push b, known.set! i (c, b, true))).1

/-- How many whole lines some filtered bytes are. -/
def linesIn : List Lines → (size : Nat) → Nat
  | [], _ => 0
  | one :: more, size => let here := min one.rows (size / (one.bytes + 1)); here + if here = one.rows then linesIn more (size - here * (one.bytes + 1)) else 0

/-- Some image data read by a browser: whether all rows came, and the pixels as the browser keeps them: multiplied by alpha, where the file can have any. In WebKit that comes only when they are laid on a canvas, and the frames of an animation that Chromium's `ImageDecoder` gives are not. -/
structure Kept where
  isWhole : Bool
  /-- Whether a line has a filter that isn't one. -/
  isOdd : Bool := false
  pixels : Array UInt32

/-- The pixels of some image data with the size in the header. `isFrame` is for one that isn't the first thing that a page sees of a file, so that Firefox doesn't show it before it is whole. -/
def kept (profile : Profile) (s : Said) (together : Together) (h : Header) (run : Run) (start : Nat) (ends : List Nat) (isFrame : Bool := false) : Kept :=
  let (data, given) := inflate profile h run start ends
  let all := linesOf h
  let (lines, done) := unfilter h.pixelBytes data given all 0 0 .empty
  let convert? := s.convert? profile
  let gamma := match profile with
    | .chromium => none
    | .webkit => if together.isSpoiled then none else together.gamma
    -- One that is too small or too large is not corrected.
    | .firefox => if convert?.isSome then none else s.gamma.filter fun v => 1000 ≤ v && v ≤ 10000000
  let significant := if profile = .webkit then (s.significant.map fun b => (b.extract 0 (if h.type = .truecolor || h.type = .truecolorWithAlpha then 3 else 1)).toList.foldl (fun n v => max n v.toNat) 0).getD 0 else 0
  let pixel := pixelOf profile { s with header := h } (tonesOf profile gamma significant (h.bitDepth = 16))
  let isWhole := done = (all.map (·.rows)).sum
  let ground : UInt32 := if profile = .firefox && !s.hasAlpha then 0xffffffff else 0
  let isPlain := profile = .webkit || !s.hasAlpha || profile = .chromium && isFrame
  let multiply : UInt32 → UInt32 := if isPlain then id else multiplied
  let convert : UInt32 → UInt32 := match convert? with | some f => if profile = .chromium && !isFrame then f else fun c => multiply (f c) | none => multiply
  let change (pixels : Array UInt32) : Array UInt32 := if convert?.isNone && isPlain then pixels else converted convert pixels
  let pixel (start k : Nat) : UInt32 := pixel lines start k
  -- Rows that never came aren't converted in Firefox, and white stays white, clear stays clear.
  let pixels := if profile ≠ .firefox || isWhole || isFrame || !h.interlaced then change (paint h pixel ground done)
    -- The colors are interpolated as they stand in the surface: behind what changes them, and multiplied by alpha, where they have one.
    else if s.hasAlpha then interpolated h (fun start k => convert (pixel start k)) ground done (if convert?.isSome then 2 else 1)
    else change (interpolated h pixel ground done 1)
  { isWhole, isOdd := done < (linesIn all given), pixels }

/-- A color as a page gets it from a canvas, whose colors are multiplied by alpha: in Firefox as `UnpremultiplyChunkFallback` has it. -/
def Profile.seen (profile : Profile) (c : UInt32) : UInt32 := match profile with
  | .firefox => divided c
  | _ => raised c

/-- A color multiplied by its alpha in WebKit, without what is behind the point (`premultipliedFlooring`, `fastDivideBy255`). -/
def floored (c : UInt32) : UInt32 :=
  let a := c >>> 24
  let of (shift : UInt32) : UInt8 := ((c >>> shift &&& 255) * a / 255).toUInt8
  if a = 0 then 0 else if a = 255 then c else argb a.toUInt8 (of 16) (of 8) (of 0)

/-- The picture of some image data with the size in the header. -/
def pictureOf (profile : Profile) (s : Said) (together : Together) (run : Run) (start : Nat) (ends : List Nat) : Array UInt32 :=
  let own := (kept profile s together s.header run start ends).pixels
  if s.hasAlpha then converted (fun c => profile.seen (if profile = .webkit then floored c else c)) own else own

/-! ## Files -/

/-- What a reader of libpng's does with a chunk in front of the image data; none for an error. `isNew` is for 1.6.59, which Firefox has, and not 1.6.40. -/
def Said.chunk (s : Said) (isNew : Bool) (c : Found) : Option Said := do
  let name := nameOf c.type
  let h := s.header
  if 2 ^ 31 ≤ c.length || !hasLetters c.type || isNew && byteAt c.type 2 / 32 % 2 = 1 then none
  if !c.isWhole then none
  -- Behind a header a second one is an error, and so is the end.
  if name = "IHDR" || name = "IEND" then none
  let isPalette := h.type = .indexedColor
  let isGrey := h.type = .greyscale || h.type = .greyscaleWithAlpha
  if name = "PLTE" then
    if !c.isRight && isPalette then none
    if s.palette.isSome then if isPalette || !isNew then none else return s
    if isGrey then return s
    if 768 < c.length || c.length % 3 ≠ 0 then if isPalette then none else return s
    if !c.isRight then if isNew then return s else none
    let colors := colorsFrom c.data (if isPalette then 2 ^ h.bitDepth else 256)
    if colors.isEmpty then none
    if isNew && !isPalette && s.clear.isSome then return s
    return { s with palette := some colors, clear := none }
  if isCritical c.type then none
  if !c.isRight then return s
  let data := c.data
  let isEarly := s.palette.isNone
  match name with
  | "tRNS" =>
    if s.clear.isSome then return s
    let isOwn : Bool := match h.type with
      | .greyscale => c.length = 2
      | .truecolor => c.length = 6
      | .indexedColor => s.palette.any fun p => 0 < c.length && c.length ≤ p.size
      | _ => false
    return if isOwn then { s with clear := some data } else s
  | "gAMA" => return if isEarly && s.gamma.isNone && c.length = 4 && Raster.bigEndian data 0 4 < 2 ^ 31 then { s with gamma := some (Raster.bigEndian data 0 4) } else s
  | "cHRM" => return if isEarly && s.points.isNone && c.length = 32 && !(numbersFrom data).contains (2 ^ 31) then { s with points := some (numbersFrom data) } else s
  | "sRGB" => return if isEarly && !s.isSrgb && c.length = 1 && byteAt data 0 < 4 then { s with isSrgb := true } else s
  | "cICP" => return if isEarly && s.codes.isNone && c.length = 4 then { s with codes := some data } else s
  | "iCCP" => return if isEarly then { s with hasProfile := true } else s
  | "sBIT" => return if isEarly && s.significant.isNone && isSignificant h data then { s with significant := some data } else s
  | "eXIf" => return if s.exif.isNone && 4 ≤ c.length then { s with exif := some data } else s
  | _ => return s

/-- Which way up the data of an `eXIf` say that the picture is. -/
def orientationOf (data : ByteArray) : Raster.Orientation := Id.run do
  let isLittle := data.extract 0 4 = eXIf.littleEndian
  if !isLittle && data.extract 0 4 ≠ eXIf.bigEndian || data.size < 8 then return {}
  let number (i count : Nat) : Nat := if data.size < i + count then 0 else if isLittle then Raster.littleEndian data i count else Raster.bigEndian data i count
  let start := number 4 4
  for k in [0:number start 2] do
    let i := start + 2 + 12 * k
    if number i 2 = 0x112 && number (i + 2) 2 = 3 && number (i + 4) 4 = 1 then
      match number (i + 8) 2 with
      | 1 => return {}
      | 2 => return { isFlipped := true }
      | 3 => return { quarters := 2 }
      | 4 => return { quarters := 2, isFlipped := true }
      | 5 => return { quarters := 1, isFlipped := true }
      | 6 => return { quarters := 1 }
      | 7 => return { quarters := 3, isFlipped := true }
      | 8 => return { quarters := 3 }
      | _ => pure ()
  return {}

def turned (o : Raster.Orientation) (p : Picture) : Picture :=
  if o = {} then p else
    let (width, height) := o.size p.width p.height
    { width, height, pixels := Array.ofFn fun i : Fin (width * height) => let (x, y) := o.place p.width p.height (i.val % width) (i.val / width); p.pixels[y * p.width + x]?.getD 0 }

/-- What a reader knows when the image data begin. -/
structure Opened where
  said : Said
  together : Together := {}
  chunks : Array Found
  /-- The first chunk with image data, and its place in the file. -/
  first : Nat
  start : Nat

/-- A file up to its image data. -/
def open_ (profile : Profile) (data : ByteArray) : Except Stop Opened := do
  let refuse {α : Type} : Except Stop α := throw .refused
  if data.extract 0 8 ≠ signature then refuse
  let chunks := chunksFrom data (data.size / 12 + 1) 8 #[]
  let some top := chunks[0]? | refuse
  if nameOf top.type ≠ "IHDR" || top.length ≠ 13 || !top.isRight then refuse
  let some header := headerFrom top.data | refuse
  let some first := chunks.findIdx? fun c => nameOf c.type = "IDAT" | refuse
  let front := chunks.toList.take first |>.drop 1
  let start := front.foldl (fun n c => n + 12 + c.length) (8 + 25)
  let size := header.width * header.height
  match profile with
  | .chromium =>
    let some own := front.foldlM (init := ({ said := { header } } : Crate)) Crate.chunk | refuse
    if 1000000 < header.width || 1000000 < header.height || 2 ^ 29 ≤ size then refuse
    if header.type = .indexedColor && own.said.palette.isNone then throw (.empty header.width header.height)
    return { said := own.said, chunks, first, start := start + 8 }
  | _ =>
    let some said := front.foldlM (init := ({ header } : Said)) fun s c => s.chunk (profile = .firefox) c | refuse
    if header.type = .indexedColor && said.palette.isNone || 2 ^ 29 ≤ size || profile = .firefox && 2 ^ 31 ≤ 4 * size || profile = .webkit && (1000000 < header.width || 1000000 < header.height) then refuse
    -- Those behind the palette count for nothing.
    let early := front.takeWhile fun c => nameOf c.type ≠ "PLTE" || header.type = .greyscale || header.type = .greyscaleWithAlpha
    return { said, together := (early.filter (·.isRight)).foldl Together.add {}, chunks, first, start := start + 8 }

/-- The static image of a file as a page shows it. -/
def Profile.still? (profile : Profile) (data : ByteArray) : Option Picture := match open_ profile data with
  | .error .refused => none
  | .error (.empty width height) => some { width, height, pixels := .replicate (width * height) 0 }
  | .ok own =>
    let run := imageRun own.chunks own.chunks.size own.first { next := own.first }
    let ends := ((List.range own.chunks.size).drop own.first).foldl (init := ([], 0)) (fun (all, n) i => match own.chunks[i]? with
      | some c => if nameOf c.type = "IDAT" then ((n + c.data.size) :: all, n + c.data.size) else (all, n)
      | none => (all, n)) |>.1
    let h := own.said.header
    -- An error that isn't a wrong sum takes the whole picture with it in Firefox: too few compressed data with a chunk behind them, and a filter that isn't one.
    let isLost := profile = .firefox && ((kept profile own.said own.together h run own.start ends).isOdd || run.broken.isNone && !run.isCut && !(Libpng.rows false run.chunks (sizesOf h)).isEnded)
    let picture : Picture := { width := h.width, height := h.height, pixels := if isLost then .replicate (h.width * h.height) 0 else pictureOf profile own.said own.together run own.start ends }
    some (if profile = .webkit then picture else turned ((own.said.exif.map orientationOf).getD {}) picture)

end Images.Png.Browser
