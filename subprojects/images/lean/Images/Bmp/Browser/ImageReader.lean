/- Ported from Chromium and WebKit, and under their licenses, which are in `spec-data/chromium/159.0.8154.112/LICENSE.md` and `spec-data/webkit/2413/LICENSE.md`. -/
import Images.Bmp.Browser.Drawing
import Images.Bmp.Inside

/-!
# The reader of bitmaps and icons that WebKit has, and Chromium for icons (spec 066 FR6, FR9, FR15)

`BMPImageReader.cpp` and `ICOImageDecoder.cpp` of WebKit at 89ba57fa, and what became of them in Chromium 159.0.8154.112, `bmp_image_reader.cc` and `ico_image_decoder.cc`, which takes more headers and compressions (`isBlink`).
-/

namespace Images.Bmp.Browser

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/bmp/BMPImageReader.cpp#L129-L160
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/bmp/BMPImageReader.cpp#L204-L278
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/bmp/BMPImageReader.cpp#L280-L379
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/bmp/BMPImageReader.cpp#L381-L474
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/bmp/BMPImageReader.cpp#L476-L508
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/bmp/bmp_image_reader.cc#L156-L193
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/bmp/bmp_image_reader.cc#L239-L409
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/bmp/bmp_image_reader.cc#L411-L507
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/bmp/bmp_image_reader.cc#L534-L681
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/bmp/bmp_image_reader.cc#L683-L729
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
    -- The mask for alpha counts also where the others don't: in WebKit with 32 bits, and in Chromium with any.
    else plain h.bits (if (isLate || isBlink && h.size = 56) && (isBlink || h.bits = 32) then number data (i + 52) 4 else if h.bits = 32 then 0xff000000 else 0)
  let cut (mask : Nat) : Nat := mask % 2 ^ h.bits
  let own : Masks := { red := cut own.red, green := cut own.green, blue := cut own.blue, alpha := cut own.alpha }
  let all := [own.red, own.green, own.blue, own.alpha]
  if all.any hasGap || !(all.foldl (fun (seen, isRight) mask => (seen ||| mask, isRight && seen &&& mask = 0)) (0, true)).2 then fail
  return { width, height, isTopDown, form := if isRuns then .runs none else .masks h.bits own, start := if bits = 0 then behind + size else bits }

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/bmp/BMPImageReader.cpp#L510-L642
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/bmp/BMPImageReader.cpp#L644-L780
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/bmp/bmp_image_reader.cc#L764-L920
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/bmp/bmp_image_reader.cc#L922-L1040
/-- How they draw. An index that the table doesn't have ends the picture in WebKit. Of fewer bits than 8 Chromium takes the nearest share of 255, and WebKit puts zeros behind them. -/
def Way.webkit (isBlink : Bool) : Way where
  byte c v := if 8 < c.length then (v >>> (c.length - 8)).toUInt8 else if isBlink then (Sample.mk v c.most).byte else (v <<< (8 - c.length)).toUInt8
  other? := if isBlink then some black else none
  waits _ := true
  isStrict := true

/-! ## Icons -/

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/bmp/BMPImageReader.cpp#L60-L127
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ico/ICOImageDecoder.cpp#L82-L87
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/bmp/bmp_image_reader.cc#L70-L154
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/ico/ico_image_decoder.cc#L65-L71
/-- The bitmap at byte `i` of an icon file. In Chromium the mask counts unless an alpha value isn't 0, and in WebKit unless a pixel isn't opaque. It begins behind the last row, and behind runs with the two bytes that end these. -/
def entryBitmap (isBlink : Bool) (data : ByteArray) (i : Nat) (size : Nat × Nat) : Picture := match webkit isBlink data i 0 (some size) with
  | .error why => why.picture?.getD default
  | .ok p =>
    let (out, start, isWhole) := p.draw (.webkit isBlink) data
    let hasMask := isWhole && if isBlink then !out.hasAlpha else !out.isClear
    p.turned (if hasMask then p.masked data start out.pixels else out.pixels)

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ico/ICOImageDecoder.cpp#L283-L322
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/ico/ico_image_decoder.cc#L307-L349
/-- An entry of a directory as these two order them. The number of colors counts where that of bits is not said. -/
def bitsOf (kind : Ico.Kind) (e : Ico.Entry) : Nat :=
  if kind = .icon && e.bitCount ≠ 0 then e.bitCount else ((List.range 9).find? fun n => (if e.size.colorCount = 0 then 256 else e.size.colorCount) - 1 < 2 ^ n).getD 8

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ico/ICOImageDecoder.cpp#L134-L140
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ico/ICOImageDecoder.cpp#L190-L231
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ico/ICOImageDecoder.cpp#L233-L255
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ico/ICOImageDecoder.cpp#L257-L281
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ico/ICOImageDecoder.cpp#L324-L333
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/ico/ico_image_decoder.cc#L107-L114
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/ico/ico_image_decoder.cc#L195-L246
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/ico/ico_image_decoder.cc#L248-L267
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/ico/ico_image_decoder.cc#L269-L305
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/ico/ico_image_decoder.cc#L351-L364
/-- The picture of an icon file in WebKit and Chromium: the largest entry, of two that are as large the one with more bits, and of these the first one. An entry that begins inside of the directory spoils the file. The bytes of an entry go up to the end
of the file, whatever it says. `png?` is what the browser has of a PNG file, which it reads with the same code as one that is no icon; its second argument says whether the directory has nothing else.

Where more than 16 entries are equal WebKit can show another one than the first, and Chromium where more than 23 are: what the sort of each program's library leaves in front. -/
def iconOf (isBlink : Bool) (png? : ByteArray → (isAlone : Bool) → Option Picture) (data : ByteArray) : Option Picture := do
  let f ← (Ico.read data).toOption
  let sizeOf (e : Ico.Entry) : Nat × Nat := (Ico.sideOf e.size.width, Ico.sideOf e.size.height)
  guard (f.entries.all fun e => 6 + 16 * f.entries.size ≤ e.imageOffset)
  let first ← f.entries[0]?
  let best := f.entries.foldl (init := first) fun best e =>
    let area (e : Ico.Entry) : Nat := (sizeOf e).1 * (sizeOf e).2
    if area best < area e || area best = area e && bitsOf f.kind best < bitsOf f.kind e then e else best
  let size := sizeOf best
  if data.extract best.imageOffset (best.imageOffset + 4) = ⟨#[137, 80, 78, 71]⟩ then
    match png? (data.extract best.imageOffset data.size) (f.entries.size = 1) with
    | some p => if (p.width, p.height) = size then return p else (Stop.empty size.1 size.2).picture?
    | none => (Stop.empty size.1 size.2).picture?
  else return entryBitmap isBlink data best.imageOffset size

end Images.Bmp.Browser
