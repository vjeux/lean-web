import Raster.Bitmap

/-!
# What a page takes from Exif (spec 066 FR7, FR9, FR15)

Exif is a TIFF file, which stands in a segment of a JPEG file and in the chunk `eXIf` of a PNG file: directories of entries, each with a number that says what it is about. One says which way up the picture is, and others its resolution and its size.
Where these two fit the number of its pixels, an element is as large as the resolution says (HTML §4.8.4.3.6). Here is how the pinned browsers read it, by their sources:

* Chromium 159.0.8154.112: `exif_parse.rs` of Skia, and `ExtractDensityCorrectedSize` of Blink. The first right value counts, also one of the directory with the entries that are Exif's own. What HTML asks for is done with the same values (`ofText`);
* Firefox 162.0.2: `EXIF.cpp`. The last right value counts, and the first entry that isn't as it has to be ends its directory;
* WebKit at 89ba57fa: `JPEGImageDecoder.cpp`. Only the way up counts, by the first entry for it, whatever its value is.
-/

namespace Images.Exif

/-- Which way up a picture is by the number that Exif has for it, from 1 to 8. -/
def orientationBy? : Nat → Option Raster.Orientation
  | 1 => some {}
  | 2 => some { isFlipped := true }
  | 3 => some { quarters := 2 }
  | 4 => some { quarters := 2, isFlipped := true }
  | 5 => some { quarters := 1, isFlipped := true }
  | 6 => some { quarters := 1 }
  | 7 => some { quarters := 3, isFlipped := true }
  | 8 => some { quarters := 3 }
  | _ => none

/-- What it says to a page. -/
structure Said where
  way : Raster.Orientation := {}
  /-- How large an element is, where that isn't the size of the picture. -/
  size? : Option (Nat × Nat) := none
deriving Repr, DecidableEq, Inhabited

/-! ## Files -/

/-- The numbers of a TIFF file, none beyond its end. -/
structure Tiff where
  data : ByteArray
  isLittle : Bool

def Tiff.number? (t : Tiff) (i count : Nat) : Option Nat :=
  if t.data.size < i + count then none else some (if t.isLittle then Raster.littleEndian t.data i count else Raster.bigEndian t.data i count)

/-- Bytes that begin with the order of their numbers, by two letters, and the number 42. -/
def tiff? (data : ByteArray) : Option Tiff := do
  let isLittle := data.extract 0 2 = "II".toUTF8
  guard (isLittle || data.extract 0 2 = "MM".toUTF8)
  let t : Tiff := { data, isLittle }
  guard ((← t.number? 2 2) = 42)
  return t

/-- The values of the types that count here: one number of 16 bits, or one of 32. -/
def Tiff.short? (t : Tiff) (type count place : Nat) : Option Nat := if type = 3 && count = 1 then t.number? place 2 else none
def Tiff.long? (t : Tiff) (type count place : Nat) : Option Nat := if type = 4 && count = 1 then t.number? place 4 else none

/-- One fraction, which stands where the value says. -/
def Tiff.ratio? (t : Tiff) (type count place : Nat) : Option (Nat × Nat) := do
  guard (type = 5 && count = 1)
  let i ← t.number? place 4
  return (← t.number? i 4, ← t.number? (i + 4) 4)

/-- What `go` makes of the entries of a directory, one after the other, as long as they are all there: number, type, count, and where the value is. It says itself when it is through. -/
def entries {α : Type} (t : Tiff) (start : Nat) (first : α) (go : α → (tag type count place : Nat) → α × Bool) : α :=
  let rec each : Nat → Nat → α → α
    | 0, _, own => own
    | more + 1, i, own => match t.number? i 2, t.number? (i + 2) 2, t.number? (i + 4) 4, t.number? (i + 8) 4 with
      | some tag, some type, some count, some _ => let (own, isThrough) := go own tag type count (i + 8); if isThrough then own else each more (i + 12) own
      | _, _, _, _ => own
  each ((t.number? start 2).getD 0) (start + 2) first

/-! ## The text, and Chromium -/

/-- The values that count so far. A resolution is a fraction. -/
structure Values where
  way? : Option Raster.Orientation := none
  across? : Option (Nat × Nat) := none
  down? : Option (Nat × Nat) := none
  unit? : Option Nat := none
  width? : Option Nat := none
  height? : Option Nat := none

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/rust/exif/exif_parse.rs#L133-L260
/-- `parse_ifd`: what counts already stays. -/
def Values.first (t : Tiff) (v : Values) (tag type count place : Nat) : Values :=
  let ratio? (_ : Unit) : Option (Nat × Nat) := t.ratio? type count place
  let size? (_ : Unit) : Option Nat := t.short? type count place <|> t.long? type count place
  match tag with
  | 0x112 => { v with way? := v.way? <|> (t.short? type count place).bind orientationBy? }
  | 0x11a => { v with across? := v.across?.orElse ratio? }
  | 0x11b => { v with down? := v.down?.orElse ratio? }
  | 0x128 => { v with unit? := v.unit? <|> t.short? type count place }
  | 0xa002 => { v with width? := v.width?.orElse size? }
  | 0xa003 => { v with height? := v.height?.orElse size? }
  | _ => v

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/rust/exif/exif_parse.rs#L265-L288
/-- The first right value of each, in the first directory and in the one of Exif's own entries, to which only the first pointer is followed. None for data that are no TIFF file. -/
def Values.of? (data : ByteArray) : Option Values := do
  let t ← tiff? data
  let inside (v : Values) (start : Nat) : Values := entries t start v fun v tag type count place => (v.first t tag type count place, false)
  return (entries t (← t.number? 4 4) ({}, false) fun (v, hasFollowed) tag type count place =>
    let other? := if tag = 0x8769 && !hasFollowed then t.long? type count place else none
    (if let some start := other? then (inside v start, true) else (v.first t tag type count place, hasFollowed), false)).1

/-- The preferred dimensions of an image (HTML §4.8.4.3.6): those that Exif says, where they are exactly the physical ones by a resolution in dots for an inch, of which CSS has 72. -/
def Values.size? (v : Values) (physicalWidth physicalHeight : Nat) : Option (Nat × Nat) := do
  let (dimX, dimY) := (← v.width?, ← v.height?)
  let (resX, resY) := (← v.across?, ← v.down?)
  let fits (physical dim : Nat) (res : Nat × Nat) : Bool := 0 < dim && 0 < res.1 && 0 < res.2 && physical * 72 * res.2 = dim * res.1
  guard (fits physicalWidth dimX resX && fits physicalHeight dimY resY && v.unit? = some 2)
  return (dimX, dimY)

/-- What HTML (§4.8.4.3.6) and CSS Images 3 (§4.1, `from-image`) make of it for a picture with this width and height. How Exif itself says it is not read here: its standard has no copy that may be (`docs/open-points.md`). -/
def ofText (data : ByteArray) (width height : Nat) : Said :=
  let v := (Values.of? data).getD {}
  let way := v.way?.getD {}
  { way, size? := (v.size? width height).map fun (w, h) => way.size w h }

/-- The nearest whole number, half of the way up, as an `int`. -/
def rounded (v : Float32) : Nat := min v.round.toUInt32.toNat (2 ^ 31 - 1)

/-- A fraction in binary32, as both browsers have it. -/
def over (own : Nat × Nat) : Float32 := own.1.toUInt32.toFloat32 / own.2.toUInt32.toFloat32

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/image_decoder.cc#L103-L128
/-- `ExtractDensityCorrectedSize`: the size that Exif says, where it is that of the picture by 72 dots for an inch. What is next to nothing counts as nothing. -/
def Values.sizeInChromium? (v : Values) (width height : Nat) : Option (Nat × Nat) := do
  let least (x : Float32) : Float32 := if Float32.ofScientific 1 false 0 / 1048576 < x then x else 0
  let dots (own? : Option (Nat × Nat)) : Float32 := match own? with | some (above, below) => if below = 0 then 0 else least (over (above, below)) | none => 0
  let (across, down) := (dots v.across?, dots v.down?)
  let (w, h) := (v.width?.getD 0, v.height?.getD 0)
  guard (v.unit? = some 2 && across != 0 && down != 0 && 0 < w && w < 2 ^ 31 && 0 < h && h < 2 ^ 31)
  let by_ (size : Nat) (dots : Float32) : Nat := rounded (least ((size * 72).toUInt32.toFloat32 / dots))
  guard (by_ width across = w && by_ height down = h)
  return (w, h)

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/image_decoder.cc#L973-L983
/-- Of a picture with this width and height. Blink asks for the size only in JPEG files. -/
def inChromium (data : ByteArray) (width height : Nat) : Said :=
  let v := (Values.of? data).getD {}
  let way := v.way?.getD {}
  { way, size? := (v.sizeInChromium? width height).map fun (w, h) => way.size w h }

/-! ## Firefox and WebKit -/

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L56-L91
/-- `ResolutionFromParsedData`, `Resolution`: how many pixels there are for one of CSS, across and down, where the size that Exif says is that of the picture by this. An element gets the size of the picture as it is shown by the same. -/
def Values.sizeInFirefox? (v : Values) (way : Raster.Orientation) (width height : Nat) : Option (Nat × Nat) := do
  let dots (own : Nat × Nat) : Float32 := if v.unit? = some 3 then over own / (1 / 2.54) else over own / 72
  let (across, down) := (dots (← v.across?), dots (← v.down?))
  guard v.unit?.isSome
  let by_ (size : Nat) (dots : Float32) : Nat := if dots == 1 then size else rounded (size.toUInt32.toFloat32 / dots)
  guard (v.width? = some (by_ width across) && v.height? = some (by_ height down))
  let (w, h) := way.size width height
  return (by_ w across, by_ h down)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L96-L238
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L263-L380
/-- Of a picture with this width and height. Firefox goes through directories inside of others, up to 17 of them, and comes back. What is left to do is where the next entry of each of them is, and how many it has still. -/
def inFirefox (data : ByteArray) (width height : Nat) : Said :=
  let found : Option Values := do
    let t ← tiff? data
    let first ← t.number? 4 4
    guard (first ≤ 65536)
    let directory (start : Nat) : List (Nat × Nat) := ((t.number? start 2).map fun count => (start + 2, count)).toList
    let rec go : Nat → List (Nat × Nat) → Values → Values
      | 0, _, v => v
      | _, [], v => v
      | more + 1, (_, 0) :: rest, v => go more rest v
      | more + 1, (i, left + 1) :: rest, v =>
        match t.number? i 2, t.number? (i + 2) 2, t.number? (i + 4) 4 with
        | some tag, some type, some count =>
          let next := (i + 12, left) :: rest
          let place := i + 8
          let ratio? : Option (Nat × Nat) := (t.ratio? type count place).filter fun (above, below) => above ≠ 0 && below ≠ 0
          let size? : Option Nat := t.short? type count place <|> t.long? type count place
          -- An entry that isn't right ends its directory.
          let goOn (new? : Option Values) : Values := match new? with
            | some new => go more next new
            | none => go more rest v
          match tag with
          | 0x112 => goOn (((t.short? type count place).bind orientationBy?).map fun way => { v with way? := some way })
          | 0x128 => goOn (((t.short? type count place).filter fun unit => unit = 2 || unit = 3).map fun unit => { v with unit? := some unit })
          | 0x11a => goOn (ratio?.map fun own => { v with across? := some own })
          | 0x11b => goOn (ratio?.map fun own => { v with down? := some own })
          | 0xa002 => goOn (size?.map fun own => { v with width? := some own })
          | 0xa003 => goOn (size?.map fun own => { v with height? := some own })
          | 0x8769 => match t.number? place 4 with
            | some start => go more (if rest.length < 16 then directory start ++ next else next) v
            | none => go more rest v
          | _ => go more next v
        | _, _, _ => go more rest v
    return go 65536 (directory first) {}
  let v := found.getD {}
  let way := v.way?.getD {}
  { way, size? := v.sizeInFirefox? way width height }

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L128-L199
/-- None without an entry for the way up. -/
def inWebkit? (data : ByteArray) : Option Said :=
  let found : Option Nat := do
    let t ← tiff? data
    let start ← t.number? 4 4
    guard (start < t.data.size)
    entries t start none fun _ tag type count place => if tag = 0x112 && type = 3 && count = 1 then (t.number? place 2, true) else (none, false)
  found.map fun number => { way := (orientationBy? number).getD {} }

end Images.Exif
