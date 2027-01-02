import Images.Bmp.Decode
import Images.Browser.Film
import Images.Ico.File

/-!
# How the readers of browsers draw bitmaps (spec 066 FR6, FR9, FR15)

Microsoft's pages leave open what a reader does with a file that breaks their rules, and they don't have every form that browsers take: headers of 16 to 64 bytes, pixels of 2 bits, runs of whole colors, a fourth mask behind the header. What the readers of the three pinned browsers have in common is here, and
`Way` has the places where they part. What each reads of a header, and its way, is in a module of its own.

A picture has the numbers of the file. What color they mean is in `Bitmap.colors`.
-/

namespace Images.Bmp.Browser

/-- What a file shows when a reader gives it up. Where the size is known the page has a picture of that size, in which nothing is drawn. -/
inductive Stop where
  | refused
  | empty (width height : Nat)
deriving Repr, DecidableEq, Inhabited

/-! ## Headers -/

/-- `bytes` bytes from byte `i` on as a number, the lowest first; 0 where the file has not all of them. -/
def number (data : ByteArray) (i bytes : Nat) : Nat := if i + bytes ≤ data.size then Raster.littleEndian data i bytes else 0

/-- The same with 32 bits, of which the highest one is the sign. -/
def signed (data : ByteArray) (i : Nat) : Int := let v := number data i 4; if v < 2 ^ 31 then v else (v : Int) - 2 ^ 32

/-- What a header says. -/
structure Head where
  size : Nat
  width : Int
  height : Int
  bits : Nat
  compression : Nat := 0
  imageSize : Nat := 0
  used : Nat := 0
deriving Repr, Inhabited

/-- The header at byte `i`. A short one says 0 for what it has no place for. -/
def headAt (data : ByteArray) (i : Nat) : Head :=
  let size := number data i 4
  if size = 12 then { size, width := number data (i + 4) 2, height := number data (i + 6) 2, bits := number data (i + 10) 2 }
  else
    let of (at_ : Nat) : Nat := if at_ + 4 ≤ size then number data (i + at_) 4 else 0
    { size, width := signed data (i + 4), height := signed data (i + 8), bits := number data (i + 14) 2, compression := of 16, imageSize := of 20, used := of 32 }

/-- The sizes of the second header of OS/2, of which a file can have fewer bytes than all 64. -/
def isOs2 (size : Nat) : Bool := 16 ≤ size && size ≤ 64 && size ≠ 40 && (size % 4 = 0 || size = 42 || size = 46)

/-- How pixels stand in the file. -/
inductive Form where
  /-- An index into the table, with so many bits. -/
  | indices (bits : Nat)
  /-- A color by masks, with so many bits. -/
  | masks (bits : Nat) (own : Masks)
  /-- Runs of indices, or with `none` of whole colors. -/
  | runs (depth : Option Depth)
deriving Repr, Inhabited

/-- What a reader knows of a bitmap in front of its pixels. -/
structure Plan where
  width : Nat
  height : Nat
  isTopDown : Bool
  form : Form
  table : Array UInt32 := #[]
  start : Nat
deriving Repr, Inhabited

/-- How many bits of a mask stand together from its lowest one on. -/
def lengthOf (mask : Nat) : Nat := let own := mask >>> shiftOf mask; ((List.range 33).find? (!own.testBit ·)).getD 33

/-- Whether a mask has other bits than these. -/
def hasGap (mask : Nat) : Bool := mask >>> shiftOf mask ≠ 2 ^ lengthOf mask - 1

/-- The colors of a table, with three bytes or four for each, opaque. A pixel that has none is black where a reader gives it one (`Plan.color?`). -/
def tableAt (data : ByteArray) (i each count : Nat) : Array UInt32 :=
  .ofFn fun k : Fin count => let at_ := i + each * k.val; argb 255 (data[at_ + 2]?.getD 0) (data[at_ + 1]?.getD 0) (data[at_]?.getD 0)

/-- Four masks at a place, or three. -/
def masksAt (data : ByteArray) (i : Nat) (hasAlpha : Bool) : Masks :=
  { red := number data i 4, green := number data (i + 4) 4, blue := number data (i + 8) 4, alpha := if hasAlpha then number data (i + 12) 4 else 0 }

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/graphics/ImageBackingStore.h#L191-L204
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/image_decoder.h#L587-L594
/-- How many pixels a picture can have in the two browsers that come from WebKit (`ImageBackingStore::isOverSize`, `ImageDecoder::SizeCalculationMayOverflow`), and as it was seen in all three: a GIF file of 16,384 × 32,767 pixels has a size in each of them,
and one of 16,384 × 32,768 is refused by Chromium and WebKit, and has nothing to draw in Firefox. It is the same between 23,170 × 23,170 and 23,171 × 23,170. -/
def mostPixels : Nat := 2 ^ 29 - 1

def plain (bits : Nat) (alpha : Nat := 0) : Masks := { plainMasks bits with alpha }

/-! ## Colors -/

/-- A mask, where its bits begin and how many it has. -/
structure Channel where
  mask : Nat
  shift : Nat := shiftOf mask
  length : Nat := lengthOf mask
  most : Nat := 2 ^ length - 1

/-- The masks of a picture. -/
structure Channels where
  red : Channel
  green : Channel
  blue : Channel
  alpha : Channel

def Channels.of (m : Masks) : Channels := ⟨{ mask := m.red }, { mask := m.green }, { mask := m.blue }, { mask := m.alpha }⟩

def black : UInt32 := 0xff000000

/-! ## Pixels -/

/-- What is drawn, row by row as the file has the rows. -/
structure Drawn where
  pixels : Array UInt32
  /-- Whether WebKit knows of a pixel that isn't opaque. -/
  isClear : Bool := false
  /-- Whether a pixel had an alpha value that isn't 0. -/
  hasAlpha : Bool := false
  /-- Whether one before had one that is. -/
  hasZero : Bool := false
  /-- Whether a move was among the runs. -/
  hasMoved : Bool := false
deriving Inhabited

/-- What two bytes or more of the runs say. -/
inductive Op where
  /-- So many pixels with two colors in turn. -/
  | run (count : Nat) (first second : Option UInt32)
  /-- These, and the last byte of them with what fills them up. -/
  | literal (colors : List (Option UInt32)) (last : UInt8)
  | move (right up : Nat)
  | endOfLine
  | endOfBitmap
deriving Inhabited

/-- How runs end. -/
inductive End where
  /-- With the end of the bitmap, or with its last row. -/
  | whole
  /-- With the file, or where a reader gives up. -/
  | cut
deriving Repr, DecidableEq, Inhabited

/-- Where the readers part when they draw. -/
structure Way where
  /-- What the bits of a pixel that a mask has are as a byte. -/
  byte : Channel → (bits : Nat) → UInt8
  /-- The color of an index that the table doesn't have; none where it ends the picture. -/
  other? : Option UInt32 := some black
  /-- Whether alpha values of such a mask count only once one of them isn't 0: until then each pixel is opaque, and with the first one all before it are gone. -/
  waits : (mask : Nat) → Bool := fun _ => false
  /-- Whether a move beyond an edge ends the picture, and runs that go on behind the last row. If not, the move stops at the edge, and the picture ends with its last row. -/
  isStrict : Bool := false
  /-- Whether pixels that stand as they are and for which their row has less room are cut there, by how many they are, the room, and the byte that they end with. If not, they end the picture. -/
  cuts : Option Depth → (count room : Nat) → (last : UInt8) → Bool := fun _ _ _ _ => false
  /-- What stands in a picture with runs before one is drawn. -/
  ground : UInt32 := 0
  /-- From which pixel on a picture with runs gets another color at the end, by how the runs ended, the place where the next pixel would be, and the first one of that row. -/
  rest? : End → (next row : Nat) → Option (Nat × UInt32) := fun _ _ _ => none
  /-- What rows have that are missing in a picture without runs, where that isn't 0. -/
  missing? : Option UInt32 := none

/-- The color of a pixel by masks. -/
def Way.color (way : Way) (c : Channels) (pixel : Nat) : UInt32 :=
  let byte (c : Channel) : UInt8 := if c.mask = 0 then 0 else way.byte c ((pixel &&& c.mask) >>> c.shift)
  argb (if c.alpha.mask = 0 then 255 else byte c.alpha) (byte c.red) (byte c.green) (byte c.blue)

/-- The next pixel, with a color. -/
def Drawn.add (d : Drawn) (doesWait : Bool) (i : Nat) (c : UInt32) : Drawn :=
  if !doesWait || c >>> 24 = 255 && d.hasAlpha then { d with pixels := d.pixels.set! i c }
  else if c >>> 24 = 0 && !d.hasAlpha then { d with pixels := d.pixels.set! i (c ||| black), hasZero := true }
  else
    let pixels := if d.hasZero then .replicate d.pixels.size 0 else d.pixels
    { pixels := pixels.set! i c, hasAlpha := true, hasZero := false, isClear := d.isClear || d.hasZero || c >>> 24 ≠ 255 }

/-- Rows of pixels without runs, as far as the file has whole ones; false when a color is none. -/
def rows (width stride : Nat) (doesWait : Bool) (data : ByteArray) (at_ : Nat → Nat → Option UInt32) : (left y i : Nat) → (out : Drawn) → Drawn × Nat × Bool
  | 0, y, _, out => (out, y, true)
  | left + 1, y, i, out =>
    if data.size < i + stride then (out, y, true) else
      let (out, isRight) := Nat.fold width (init := (out, true)) fun x _ (out, isRight) => if !isRight then (out, false) else match at_ i x with
        | some c => (out.add doesWait (y * width + x) c, true)
        | none => (out, false)
      if isRight then rows width stride doesWait data at_ left (y + 1) (i + stride) out else (out, y, false)

/-- What is at byte `i`, and where the next one begins; none where the file ends before. -/
def op? (depth : Option Depth) (color? : Nat → Option UInt32) (data : ByteArray) (i : Nat) : Option (Op × Nat) := do
  let count := (← data[i]?).toNat
  let value ← data[i + 1]?
  let whole (i : Nat) : Option UInt32 := some (argb 255 (data[i + 2]?.getD 0) (data[i + 1]?.getD 0) (data[i]?.getD 0))
  if count ≠ 0 then match depth with
    | some .eight => let c := color? value.toNat; return (.run count c c, i + 2)
    | some .four => return (.run count (color? (nibbles value).1) (color? (nibbles value).2), i + 2)
    | none => guard (i + 4 ≤ data.size); return (.run count (whole (i + 1)) (whole (i + 1)), i + 4)
  match value with
  | 0 => return (.endOfLine, i + 2)
  | 1 => return (.endOfBitmap, i + 2)
  | 2 => return (.move (← data[i + 2]?).toNat (← data[i + 3]?).toNat, i + 4)
  | _ =>
    let n := value.toNat
    let size := ((depth.elim (3 * n) (·.size n)) + 1) / 2 * 2
    guard (i + 2 + size ≤ data.size)
    let colors := match depth with
      | some depth => (depth.literal data (i + 2) n).map color?
      | none => (List.range n).map fun k => whole (i + 2 + 3 * k)
    return (.literal colors (data[i + 1 + size]?.getD 0), i + 2 + size)

/-- Draw runs from byte `i` on, on rows in the order of the file: the pixels, the byte at which they ended, which is that of the mark for it, the place where the next pixel would be, and how they ended. A run beyond the end of its row is cut by all. -/
def runs (way : Way) (depth : Option Depth) (width height : Nat) (color? : Nat → Option UInt32) (data : ByteArray) : (fuel i x y : Nat) → (out : Drawn) → Drawn × Nat × Nat × Nat × End
  | 0, i, x, y, out => (out, i, x, y, .cut)
  | fuel + 1, i, x, y, out =>
    if !way.isStrict && height ≤ y then (out, i, x, y, .whole) else
      match op? depth color? data i with
      | none => (out, i, x, y, .cut)
      | some (op, next) =>
        if way.isStrict && height ≤ y && !(op matches .endOfBitmap) then (out, i, x, y, .cut) else
          let go := runs way depth width height color? data fuel next
          let put (x : Nat) (colors : List (Option UInt32)) (out : Drawn) : Drawn × Nat × Bool :=
            colors.foldl (init := (out, x, true)) fun (out, x, isRight) c => if !isRight || width ≤ x then (out, x, isRight) else match c with
              | some c => ({ out with pixels := out.pixels.set! (y * width + x) c }, x + 1, true)
              | none => (out, x, false)
          match op with
          | .run count first second =>
            if first.isNone || second.isNone then (out, i, x, y, .cut) else
              let (out, x, _) := put x ((List.range count).map fun k => if k % 2 = 0 then first else second) out
              go x y out
          | .literal colors last =>
            if width < x + colors.length && !way.cuts depth colors.length (width - x) last then (out, i, x, y, .cut) else
              let (out, x, isRight) := put x colors out
              if isRight then go x y out else (out, i, x, y, .cut)
          | .endOfLine => go 0 (y + 1) { out with isClear := out.isClear || x < width }
          | .endOfBitmap => (if x < width || y + 1 < height then { out with isClear := true } else out, i, x, y, .whole)
          | .move right up =>
            let out := { out with isClear := out.isClear || right ≠ 0 || up ≠ 0, hasMoved := true }
            if way.isStrict && (width < x + right || height ≤ y + up) then (out, i, x, y, .cut)
            else go (min width (x + right)) (min height (y + up)) out

/-- The pixels of a bitmap, rows in the order of the file, whether a pixel is known that isn't opaque or has alpha, where the rows or the runs end, and whether all are there. -/
def Plan.draw (p : Plan) (way : Way) (data : ByteArray) : Drawn × Nat × Bool :=
  let size := p.width * p.height
  let color? (index : Nat) : Option UInt32 := p.table[index]?.or way.other?
  let filled (out : Drawn) (first : Nat) (c : UInt32) : Drawn := { out with pixels := Nat.fold (size - first) (init := out.pixels) fun k _ out => out.set! (first + k) c }
  match p.form with
  | .runs depth =>
    let (out, i, x, y, how) := runs way depth p.width p.height color? data (data.size + 1) p.start 0 0 { pixels := .replicate size way.ground }
    (match way.rest? how (y * p.width + x) (y * p.width) with | some (first, c) => filled out first c | none => out, i, how = .whole)
  | _ =>
    let (bits, doesWait) := match p.form with
      | .masks bits own => (bits, own.alpha ≠ 0 && way.waits own.alpha)
      | .indices bits => (bits, false)
      | .runs _ => (8, false)
    let stride := strideOf p.width bits
    let at_ : Nat → Nat → Option UInt32 := match p.form with
      | .masks bits own =>
        let channels := Channels.of own
        let color (pixel : Nat) : UInt32 := way.color channels pixel
        let bytes := bits / 8
        fun i x => some (color (Raster.littleEndian data (i + x * bytes) bytes))
      | _ => fun i x => (pixelAt? data i bits x).bind color?
    let (out, y, isRight) := rows p.width stride doesWait data at_ p.height 0 p.start { pixels := .replicate size 0 }
    (match way.missing? with | some c => filled out (y * p.width) c | none => out, p.start + stride * p.height, isRight && y = p.height)

/-- Rows from the topmost one on. -/
def Plan.turned (p : Plan) (pixels : Array UInt32) : Picture :=
  { width := p.width, height := p.height
    pixels := if p.isTopDown then pixels else Nat.fold p.height (init := .emptyWithCapacity pixels.size) fun y _ out => out ++ pixels.extract ((p.height - 1 - y) * p.width) ((p.height - y) * p.width) }

/-- The same place in every picture where nothing is drawn. -/
def Stop.picture? : Stop → Option Picture
  | .refused => none
  | .empty width height => some { width, height, pixels := .replicate (width * height) 0 }

/-- Which bits of the mask behind the pixels of an icon are 1: there the picture is transparent. As far as the file has whole rows of it. -/
def Plan.masked (p : Plan) (data : ByteArray) (start : Nat) (out : Array UInt32) : Array UInt32 :=
  let stride := strideOf p.width 1
  Nat.fold p.height (init := out) fun y _ out =>
    if data.size < start + (y + 1) * stride then out
    else Nat.fold p.width (init := out) fun x _ out => if pixelAt? data (start + y * stride) 1 x = some 1 then out.set! (y * p.width + x) 0 else out

end Images.Bmp.Browser
