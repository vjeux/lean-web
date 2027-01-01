/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. What is for Chromium and for WebKit is ported from their own files, and is under the notices in `spec-data/image-crate/0.25.10/`, `spec-data/skia/m159/`, `spec-data/chromium/159.0.8154.112/` and `spec-data/webkit/2413/`, which say what is
from where. -/
import Images.Bmp.Decode
import Images.Ico.File

/-!
# What browsers make of bitmaps and icons (spec 066 FR6, FR9, FR15)

Microsoft's pages leave open what a reader does with a file that breaks their rules, and they don't have every form that browsers take: headers of 16 to 64 bytes, pixels of 2 bits, runs of whole colors, a fourth mask behind the header. Here is what
the readers of the pinned browsers do, by their sources, and as they were seen to do with the 398 files of the suite `images/bmp`:

* `Reader.crate`: Chromium 159.0.8154.112 for bitmaps, the crate `image` with its patches (`codecs/bmp/decoder.rs`), behind Skia's `SkBmpRustCodec.cpp`;
* `Reader.blink`: the same Chromium for icons, `bmp_image_reader.cc` and `ico_image_decoder.cc`, since `kRustyIcoFeature` is off;
* `Reader.gecko`: Firefox 162.0.2 for both, `nsBMPDecoder.cpp` and `nsICODecoder.cpp`;
* `Reader.webkit`: WebKit at 89ba57fa for both, `BMPImageReader.cpp` and `ICOImageDecoder.cpp`.

A picture has the numbers of the file. What color they mean is in `Bitmap.colors`.
-/

namespace Images.Bmp.Browser

/-- Which program reads. -/
inductive Reader where
  | crate
  | blink
  | gecko
  | webkit
deriving Repr, DecidableEq, Inhabited

/-- What a file shows when a reader gives it up. Where the size is known the page has a picture of that size, in which nothing is drawn. -/
inductive Stop where
  | refused
  | empty (width height : Nat)
deriving Repr, DecidableEq, Inhabited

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

/-- How many pixels a picture can have, for none of the browsers showed one of 2²⁹: a GIF file of 16,384 × 32,767 pixels has a size in each of them, and one of 16,384 × 32,768 is refused by Chromium and WebKit, and has nothing to draw in Firefox. It is the same
between 23,170 × 23,170 and 23,171 × 23,170. -/
def mostPixels : Nat := 2 ^ 29 - 1

def plain (bits : Nat) (alpha : Nat := 0) : Masks := { plainMasks bits with alpha }

/-- What the crate `image` reads of a file. A file that ends in its header or its table is refused, and so is one whose profile isn't in it. The table counts for as many colors as the header says also where the pixels begin in it. -/
def crate (data : ByteArray) : Except Stop Plan := do
  let refuse {α : Type} : Except Stop α := throw .refused
  let h := headAt data 14
  let known := [12, 40, 52, 56, 108, 124].contains h.size
  if data.size < 14 + h.size || !(known || isOs2 h.size) || data.extract 0 2 ≠ "BM".toUTF8 then refuse
  if h.width ≤ 0 || 65535 < h.width || h.height = 0 || 65535 < h.height || h.height = -2 ^ 31 then refuse
  let (width, height) := (h.width.toNat, h.height.natAbs)
  if mostPixels < width * height then refuse
  let isRuns := !known && h.compression = 4 && h.bits = 24
  let hasMasks := h.compression = 3 || h.compression = 6
  let isRight := match h.compression with
    | 0 => (if h.size = 12 then [1, 4, 8, 24] else [1, 2, 4, 8, 16, 24, 32]).contains h.bits
    | 1 => h.bits = 8
    | 2 => h.bits = 4
    | 3 | 6 => h.bits = 16 || h.bits = 32
    | _ => isRuns
  if !isRight then refuse
  let behind := 14 + h.size
  let form ← if isRuns then pure (Form.runs none)
    else if h.compression = 1 then pure (.runs (some .eight))
    else if h.compression = 2 then pure (.runs (some .four))
    else if hasMasks then do
      let hasAlpha := [56, 108, 124].contains h.size || known && h.compression = 6
      let i := if 52 ≤ h.size && known then 54 else behind
      if data.size < i + (if hasAlpha then 16 else 12) then refuse
      let own := masksAt data i hasAlpha
      if [own.red, own.green, own.blue, own.alpha].any fun mask => hasGap mask || 2 ^ h.bits ≤ mask then refuse
      pure (.masks h.bits own)
    -- Without a compression only the one mask counts, and only for whether there is alpha.
    else if h.bits = 32 && 108 ≤ h.size && number data 66 4 ≠ 0 then pure (.masks 32 (plain 32 0xff000000))
    else if 16 ≤ h.bits then pure (.masks h.bits (plain h.bits))
    else pure (.indices h.bits)
  let isEmbedded := h.size = 124 && Gen.Bmp.ColorSpace.of? (number data 70 4) = some .PROFILE_EMBEDDED && number data 126 4 ≠ 0 && number data 130 4 ≠ 0
  if isEmbedded && data.size < 14 + number data 126 4 + number data 130 4 then refuse
  let table ← if 16 ≤ h.bits then pure #[] else do
    let each := if h.size = 12 then 3 else 4
    let count := if h.used = 0 then 2 ^ h.bits else min h.used (2 ^ h.bits)
    if data.size < behind + each * count then refuse
    pure (tableAt data behind each count)
  return { width, height, isTopDown := h.height < 0, form, table, start := number data 10 4 }

/-- What Firefox reads of a bitmap: of a file, or in an icon of the bytes of an entry, where the pixels begin behind the largest table. Its size is known once the masks are there, and a table that is cut counts for nothing, as all pixels are
missing then. -/
def gecko (data : ByteArray) (isIcon : Bool) : Except Stop Plan := do
  let refuse {α : Type} : Except Stop α := throw .refused
  let i := if isIcon then 0 else 14
  let h := headAt data i
  if !isIcon && data.extract 0 2 ≠ "BM".toUTF8 || data.size < i + h.size then refuse
  if !([12, 40, 52, 56, 108, 124].contains h.size || 16 ≤ h.size && h.size ≤ 64) || isIcon && h.size ≠ 40 then refuse
  if h.width ≤ 0 || 65535 < h.width || h.height = 0 || h.height = -2 ^ 31 then refuse
  let isRight := match h.compression with
    | 0 => [1, 4, 8, 16, 24, 32].contains h.bits
    | 1 => h.bits = 8
    | 2 => h.bits = 4
    | 3 => [40, 52, 56, 108, 124].contains h.size && (h.bits = 16 || h.bits = 32)
    | _ => false
  if !isRight then refuse
  let (width, height) := (h.width.toNat, if isIcon then h.height.natAbs / 2 else h.height.natAbs)
  if height = 0 || mostPixels < width * height then refuse
  let behind := i + h.size + if h.compression = 3 && h.size = 40 then 12 else 0
  if data.size < behind then refuse
  let form : Form := match h.compression with
    | 1 => .runs (some .eight)
    | 2 => .runs (some .four)
    | 3 => .masks h.bits (masksAt data (i + 40) (56 ≤ h.size))
    | _ => if 16 ≤ h.bits then .masks h.bits (plain h.bits (if isIcon && h.bits = 32 then 0xff000000 else 0)) else .indices h.bits
  let count := if 16 ≤ h.bits then 0 else if h.used = 0 then 2 ^ h.bits else min h.used (2 ^ h.bits)
  let each := if h.size = 12 then 3 else 4
  let start := if isIcon then 40 + (if 16 ≤ h.bits then 0 else 4 * 2 ^ h.bits) else max (number data 10 4) (14 + h.size)
  if start < behind then throw (.empty width height)
  let isCut := data.size < behind + each * count
  return { width, height, isTopDown := !isIcon && h.height < 0, form, table := tableAt data behind each count, start := if isCut then data.size else start }

/-- What WebKit reads of a bitmap at byte `i`, and Chromium of one in an icon. In a file `bits` is where the pixels begin, and 0 means right behind what is in front of them, as in an icon. In an icon the entry's size has to be that of the
header. -/
def webkit (isBlink : Bool) (data : ByteArray) (i bits : Nat) (entry : Option (Nat × Nat)) : Except Stop Plan := do
  let fail {α : Type} : Except Stop α := throw (entry.elim .refused fun (w, h) => .empty w h)
  if data.size < i + 4 then fail
  let h := headAt data i
  let isWindows := [40, 108, 124].contains h.size || isBlink && (h.size = 52 || h.size = 56)
  if !(h.size = 12 || isWindows || isOs2 h.size) || data.size < i + h.size || bits ≠ 0 && bits < i + h.size then fail
  let height := if entry.isSome && h.size ≠ 12 then h.height.tdiv 2 else h.height
  if h.width ≤ 0 || 65535 < h.width || height = 0 || 65535 < height.natAbs then fail
  let isTopDown := height < 0
  let isRuns := h.compression = 4 && h.bits = 24
  -- `RLE24` and Huffman's coding are of OS/2, whichever header says so.
  let isOld := !isWindows || isRuns
  if isOld && (isTopDown || isBlink) then fail
  let hasMasks := h.compression = 3 || isBlink && h.compression = 6
  let isRight := match h.compression with
    | 0 => ([1, 4, 8, 24] ++ (if isOld then [] else [16, 32]) ++ if isBlink then [2] else []).contains h.bits
    | 1 => h.bits ≠ 0 && h.bits ≤ 8 && [1, 2, 4, 8].contains h.bits && (h.bits ≠ 2 || isBlink)
    | 2 => [1, 4].contains h.bits || isBlink && h.bits = 2
    | 4 => isRuns
    | _ => hasMasks && !isOld && (h.bits = 16 || h.bits = 32)
  if !isRight || !isBlink && isTopDown && (h.compression = 1 || h.compression = 2) then fail
  let (width, height) := (h.width.toNat, height.natAbs)
  if mostPixels < width * height || entry.any (· ≠ (width, height)) then fail
  let fail {α : Type} : Except Stop α := throw (.empty width height)
  let behind := i + h.size
  if h.bits < 16 then
    let each := if h.size = 12 then 3 else 4
    let count := if h.used = 0 then 2 ^ h.bits else min h.used (2 ^ h.bits)
    if bits ≠ 0 && bits < behind + each * count || data.size < behind + each * count then fail
    let form : Form := match h.compression with
      | 1 => .runs (some .eight)
      | 2 => .runs (some .four)
      | _ => .indices h.bits
    return { width, height, isTopDown, form, table := tableAt data behind each count, start := if bits = 0 then behind + each * count else bits }
  let isLate := h.size = 108 || h.size = 124
  let hasRoom := isLate || isBlink && 52 ≤ h.size
  let size := if !hasMasks || hasRoom then 0 else if h.compression = 6 then 16 else 12
  if bits ≠ 0 && bits < behind + size || data.size < behind + size then fail
  let own : Masks :=
    if hasMasks then masksAt data (i + 40) (if hasRoom then isLate || h.size = 56 else h.compression = 6)
    -- The mask for alpha counts also where the others don't.
    else plain h.bits (if h.bits < 32 then 0 else if isLate || isBlink && h.size = 56 then number data (i + 52) 4 else 0xff000000)
  let cut (mask : Nat) : Nat := mask % 2 ^ h.bits
  let own : Masks := { red := cut own.red, green := cut own.green, blue := cut own.blue, alpha := cut own.alpha }
  let all := [own.red, own.green, own.blue, own.alpha]
  if all.any hasGap || !(all.foldl (fun (seen, isRight) mask => (seen ||| mask, isRight && seen &&& mask = 0)) (0, true)).2 then fail
  return { width, height, isTopDown, form := if isRuns then .runs none else .masks h.bits own, start := if bits = 0 then behind + size else bits }

/-! ## Colors -/

/-- Fewer bits than 8 as Firefox makes 8 of them: again and again, the last time as many as there is room for. Of more it takes the 8 highest ones. -/
def repeated (length v : Nat) : (fuel room out : Nat) → Nat
  | 0, _, out => out
  | fuel + 1, room, out => if length < room then repeated length v fuel (room - length) (out ||| v <<< (room - length)) else out ||| v >>> (length - room)

/-- A mask, where its bits begin and how many it has. -/
structure Channel where
  mask : Nat
  shift : Nat := shiftOf mask
  length : Nat := lengthOf mask
  most : Nat := 2 ^ length - 1

/-- What a reader makes of the bits of a pixel that a mask has. -/
def Channel.byte (c : Channel) (reader : Reader) (pixel : Nat) : UInt8 :=
  if c.mask = 0 then 0 else
    let v := (pixel &&& c.mask) >>> c.shift
    match reader with
    | .gecko => (repeated c.length v 8 8 0).toUInt8
    | .webkit => if 8 < c.length then (v >>> (c.length - 8)).toUInt8 else (v <<< (8 - c.length)).toUInt8
    | .crate | .blink => if 8 < c.length then (v >>> (c.length - 8)).toUInt8 else (Sample.mk v c.most).byte

/-- The masks of a picture. -/
structure Channels where
  red : Channel
  green : Channel
  blue : Channel
  alpha : Channel

def Channels.of (m : Masks) : Channels := ⟨{ mask := m.red }, { mask := m.green }, { mask := m.blue }, { mask := m.alpha }⟩

/-- The color of a pixel by masks. -/
def Channels.color (c : Channels) (reader : Reader) (pixel : Nat) : UInt32 :=
  argb (if c.alpha.mask = 0 then 255 else c.alpha.byte reader pixel) (c.red.byte reader pixel) (c.green.byte reader pixel) (c.blue.byte reader pixel)

def black : UInt32 := 0xff000000

/-- A color of the table; none in WebKit where the table has none, which ends the picture there. In the others it is black. -/
def Plan.color? (p : Plan) (reader : Reader) (index : Nat) : Option UInt32 := match p.table[index]?, reader with
  | some c, _ => some c
  | none, .webkit => none
  | none, _ => some black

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
deriving Inhabited

/-- Whether alpha values count only once one of them isn't 0: until then each pixel is opaque, and with the first one all before it are gone. The crate and Firefox take them as they are, but Firefox not in the pixels of an icon that have 32 bits. -/
def waits (reader : Reader) (isIcon : Bool) (compression : Bool) : Bool := match reader with
  | .crate => false
  | .gecko => isIcon && !compression
  | .blink | .webkit => true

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

/-- How runs end. -/
inductive End where
  /-- With the end of the bitmap, or with its last row. -/
  | whole
  /-- With the file, or where a reader gives up. -/
  | cut
deriving Repr, DecidableEq, Inhabited

/-- Draw runs from byte `i` on, on rows in the order of the file: the pixels, the place where the next one would be, and how they ended.

The crate and Firefox end with the last row. A run beyond the end of its row is cut by all. Pixels that stand as they are and go beyond it are cut by the crate, end the picture in WebKit and also in Firefox, unless it is only one, whose index is 0
and fills up a word. A move beyond the edges stops at the edge in the first two, and ends the picture in WebKit. -/
def runs (reader : Reader) (depth : Option Depth) (width height : Nat) (color? : Nat → Option UInt32) (data : ByteArray) : (fuel i x y : Nat) → (out : Drawn) → Drawn × Nat × Nat × End
  | 0, _, x, y, out => (out, x, y, .cut)
  | fuel + 1, i, x, y, out =>
    let isStrict := reader = .webkit || reader = .blink
    if !isStrict && height ≤ y then (out, x, y, .whole) else
      match op? depth color? data i with
      | none => (out, x, y, .cut)
      | some (op, next) =>
        if isStrict && height ≤ y && !(op matches .endOfBitmap) then (out, x, y, .cut) else
          let go := runs reader depth width height color? data fuel next
          let put (x : Nat) (colors : List (Option UInt32)) (out : Drawn) : Drawn × Nat × Bool :=
            colors.foldl (init := (out, x, true)) fun (out, x, isRight) c => if !isRight || width ≤ x then (out, x, isRight) else match c with
              | some c => ({ out with pixels := out.pixels.set! (y * width + x) c }, x + 1, true)
              | none => (out, x, false)
          match op with
          | .run count first second =>
            if first.isNone || second.isNone then (out, x, y, .cut) else
              let (out, x, _) := put x ((List.range count).map fun k => if k % 2 = 0 then first else second) out
              go x y out
          | .literal colors last =>
            let isOneMore := reader = .gecko && depth = some .eight && colors.length % 2 = 0 && x + colors.length = width + 1 && last = 0
            if width < x + colors.length && reader ≠ .crate && !isOneMore then (out, x, y, .cut) else
              let (out, x, isRight) := put x colors out
              if isRight then go x y out else (out, x, y, .cut)
          | .endOfLine => go 0 (y + 1) { out with isClear := out.isClear || x < width }
          | .endOfBitmap => (if x < width || y + 1 < height then { out with isClear := true } else out, x, y, .whole)
          | .move right up =>
            let out := if right ≠ 0 || up ≠ 0 then { out with isClear := true } else out
            if isStrict && (width < x + right || height ≤ y + up) then (out, x, y, .cut)
            else go (min width (x + right)) (min height (y + up)) out

/-- The pixels of a bitmap, rows in the order of the file, and in WebKit and Blink whether a pixel is known that isn't opaque or has alpha, and where the rows end. What the file does not say is transparent, except: Firefox makes everything black that is
missing at the end, and the crate has a picture without alpha for runs, in which a pixel that nothing draws is black, but for the rows that are not complete when the file ends. -/
def Plan.draw (p : Plan) (reader : Reader) (isIcon : Bool) (data : ByteArray) : Drawn × Nat × Bool :=
  let size := p.width * p.height
  let color? := p.color? reader
  match p.form with
  | .runs depth =>
    let blank := if reader = .crate then black else 0
    let (out, x, y, how) := runs reader depth p.width p.height color? data (data.size + 1) p.start 0 0 { pixels := .replicate size blank }
    let next := y * p.width + x
    let out := match reader with
      | .gecko => { out with pixels := Nat.fold (size - next) (init := out.pixels) fun k _ out => out.set! (next + k) black }
      | .crate => if how = .whole then out else { out with pixels := Nat.fold (size - y * p.width) (init := out.pixels) fun k _ out => out.set! (y * p.width + k) 0 }
      | _ => out
    (out, data.size, how = .whole)
  | _ =>
    let (bits, doesWait) := match p.form with
      | .masks bits own => (bits, own.alpha ≠ 0 && waits reader isIcon (reader = Reader.gecko && own.alpha ≠ 0xff000000))
      | .indices bits => (bits, false)
      | .runs _ => (8, false)
    let stride := strideOf p.width bits
    let at_ : Nat → Nat → Option UInt32 := match p.form with
      | .masks bits own =>
        let channels := Channels.of own
        let color (pixel : Nat) : UInt32 := channels.color reader pixel
        let bytes := bits / 8
        fun i x => some (color (Raster.littleEndian data (i + x * bytes) bytes))
      | _ => fun i x => (pixelAt? data i bits x).bind color?
    let (out, y, isRight) := rows p.width stride doesWait data at_ p.height 0 p.start { pixels := .replicate size 0 }
    let out := if reader = Reader.gecko then { out with pixels := Nat.fold (size - y * p.width) (init := out.pixels) fun k _ out => out.set! (y * p.width + k) black } else out
    (out, p.start + stride * p.height, isRight && y = p.height)

/-- Rows from the topmost one on. -/
def Plan.turned (p : Plan) (pixels : Array UInt32) : Picture :=
  { width := p.width, height := p.height
    pixels := if p.isTopDown then pixels else Nat.fold p.height (init := .emptyWithCapacity pixels.size) fun y _ out => out ++ pixels.extract ((p.height - 1 - y) * p.width) ((p.height - y) * p.width) }

/-- The same place in every picture where nothing is drawn. -/
def Stop.picture? : Stop → Option Picture
  | .refused => none
  | .empty width height => some { width, height, pixels := .replicate (width * height) 0 }

/-! ## Icons -/

/-- Which bits of the mask behind the pixels of an icon are 1: there the picture is transparent. As far as the file has whole rows of it. -/
def Plan.masked (p : Plan) (data : ByteArray) (start : Nat) (out : Array UInt32) : Array UInt32 :=
  let stride := strideOf p.width 1
  Nat.fold p.height (init := out) fun y _ out =>
    if data.size < start + (y + 1) * stride then out
    else Nat.fold p.width (init := out) fun x _ out => if pixelAt? data (start + y * stride) 1 x = some 1 then out.set! (y * p.width + x) 0 else out

/-- The bitmap at byte `i` of an icon file in WebKit and Chromium. In Chromium the mask counts unless an alpha value isn't 0, and in WebKit unless a pixel isn't opaque. -/
def entryBitmap (isBlink : Bool) (data : ByteArray) (i : Nat) (size : Nat × Nat) : Picture := match webkit isBlink data i 0 (some size) with
  | .error why => why.picture?.getD default
  | .ok p =>
    let (out, start, isWhole) := p.draw (if isBlink then .blink else .webkit) true data
    let start := match p.form with
      | .runs depth => stepsEnd (depth.getD .eight) data (data.size + 1) p.start
      | _ => start
    let hasMask := isWhole && if isBlink then !out.hasAlpha else !out.isClear
    p.turned (if hasMask then p.masked data start out.pixels else out.pixels)

/-- An entry of a directory as these two order them. The number of colors counts where that of bits is not said. -/
def bitsOf (kind : Ico.Kind) (e : Ico.Entry) : Nat :=
  if kind = .icon && e.bitCount ≠ 0 then e.bitCount else ((List.range 9).find? fun n => (if e.size.colorCount = 0 then 256 else e.size.colorCount) - 1 < 2 ^ n).getD 8

/-- The picture of an icon file in WebKit and Chromium: the largest entry, of two that are as large the one with more bits, and of these the first one. An entry that begins inside of the directory spoils the file. The bytes of an entry go up to the end
of the file, whatever it says. -/
def iconOf (isBlink : Bool) (data : ByteArray) (limits : Limits) : Option Picture := do
  let f ← match Ico.read data with
    | .ok f => some f
    -- They don't look at the first two bytes.
    | .error _ => (Ico.read (⟨#[0, 0]⟩ ++ data.extract 2 data.size)).toOption
  let sizeOf (e : Ico.Entry) : Nat × Nat := (Ico.sideOf e.size.width, Ico.sideOf e.size.height)
  guard (f.entries.all fun e => 6 + 16 * f.entries.size ≤ e.imageOffset)
  let first ← f.entries[0]?
  let best := f.entries.foldl (init := first) fun best e =>
    let area (e : Ico.Entry) : Nat := (sizeOf e).1 * (sizeOf e).2
    if area best < area e || area best = area e && bitsOf f.kind best < bitsOf f.kind e then e else best
  let size := sizeOf best
  if data.extract best.imageOffset (best.imageOffset + 4) = ⟨#[137, 80, 78, 71]⟩ then
    match ofPng (data.extract best.imageOffset data.size) limits with
    | some p => if (p.width, p.height) = size then return p else (Stop.empty size.1 size.2).picture?
    | none => (Stop.empty size.1 size.2).picture?
  else return entryBitmap isBlink data best.imageOffset size

/-- The size that Firefox finds in the bytes of an entry, before it decodes them. -/
def geckoSize? (own : ByteArray) : Option (Nat × Nat) :=
  if Ico.isPng own then (Png.read own).1.header?.map fun h => (h.width, h.height)
  else match gecko own true with
    | .ok p => some (p.width, p.height)
    | .error _ => none

/-- The picture of a bitmap in the bytes of an entry in Firefox. What they don't hold is black, as in a file, and the mask counts where no alpha value isn't 0, if they hold all of it. -/
def geckoEntry (own : ByteArray) (bytes : Nat) (size : Nat × Nat) : Picture :=
  let none_ := (Stop.empty size.1 size.2).picture?.getD default
  match gecko own true with
  | .error _ => none_
  | .ok p =>
    let h := headAt own 0
    let stop := p.start + if h.compression = 0 then strideOf p.width h.bits * p.height else h.imageSize
    if (p.width, p.height) ≠ size then none_ else
      let (out, _, _) := p.draw .gecko true (own.extract 0 stop)
      let isSeen := out.hasAlpha || match p.form with | .runs _ => out.isClear | _ => false
      let hasMask := !isSeen && stop + strideOf p.width 1 * p.height ≤ bytes
      p.turned (if hasMask then p.masked own stop out.pixels else out.pixels)

/-- The picture of an icon file in Firefox. Entries of 40 bytes or less, or that begin inside of the directory, are none. Where two have the same size or one says 0, the sizes come from their bytes, and those without any are left out. Of the others
each one takes the place of the last one that was taken when it has as many bits and as many pixels at least. -/
def geckoIcon (data : ByteArray) (limits : Limits) : Option Picture := do
  guard (6 ≤ data.size)
  let f ← (Ico.read (⟨#[0, 0, data[2]!, 0]⟩ ++ data.extract 4 data.size)).toOption
  let all := f.entries.toList.filter fun e => 6 + 16 * f.entries.size ≤ e.imageOffset && 40 < e.bytesInRes
  let says := all.map fun e => (e, (e.size.width, e.size.height))
  let sizes := says.map (·.2)
  let known := if sizes.any (fun (w, h) => w = 0 || h = 0) || sizes.eraseDups.length < sizes.length then all.filterMap fun e => (geckoSize? (f.bytes e)).map (e, ·) else says
  let (e, size) ← known.foldl (init := none) fun (best : Option (Ico.Entry × Nat × Nat)) (e, w, h) => match best with
    | none => some (e, w, h)
    | some (own, w', h') => if own.bitCount ≤ e.bitCount && w' * h' ≤ w * h then some (e, w, h) else some (own, w', h')
  let own := f.bytes e
  if Ico.isPng own then
    match ofPng own limits with
    | some p => if (p.width, p.height) = size then return p else (Stop.empty size.1 size.2).picture?
    | none => (Stop.empty size.1 size.2).picture?
  else return geckoEntry own e.bytesInRes size

/-! ## Files -/

/-- One of the three browsers. -/
inductive Profile where
  | chromium
  | firefox
  | webkit
deriving Repr, DecidableEq, Inhabited

/-- What a page has of a bitmap file: none when it is no image there. -/
def Profile.bitmap? (profile : Profile) (data : ByteArray) : Option Picture :=
  let (reader, plan) : Reader × Except Stop Plan := match profile with
    | .chromium => (.crate, crate data)
    | .firefox => (.gecko, gecko data false)
    | .webkit => (.webkit, if data.size < 14 || data.extract 0 2 ≠ "BM".toUTF8 then .error .refused else Browser.webkit false data 14 (number data 10 4) none)
  match plan with
  | .error why => why.picture?
  | .ok p => some (p.turned (p.draw reader false data).1.pixels)

/-- What a page has of an icon or a cursor file. -/
def Profile.icon? (profile : Profile) (data : ByteArray) (limits : Limits := usual) : Option Picture := match profile with
  | .chromium => iconOf true data limits
  | .firefox => geckoIcon data limits
  | .webkit => iconOf false data limits

end Images.Bmp.Browser
