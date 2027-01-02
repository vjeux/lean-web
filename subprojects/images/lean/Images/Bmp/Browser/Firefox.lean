/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. -/
import Images.Bmp.Browser.Drawing
import Images.Png.Browser.Firefox

/-!
# What Firefox makes of bitmaps and icons (spec 066 FR6, FR9, FR15)

Firefox 162.0.2 has `nsBMPDecoder.cpp` and `nsICODecoder.cpp`.
-/

namespace Images.Bmp.Browser.Firefox

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L480-L494
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L498-L526
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L528-L692
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L694-L701
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L703-L788
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L956-L1007
/-- What Firefox reads of a bitmap: of a file, or in an icon of the bytes of an entry, where the pixels begin behind the largest table. Its size is known once the masks are there, and can be 0 one way or both. A table that is cut counts for nothing, as all
pixels are missing then. -/
def gecko (data : ByteArray) (isIcon : Bool) : Except Stop Plan := do
  let refuse {α : Type} : Except Stop α := throw .refused
  let i := if isIcon then 0 else 14
  let h := headAt data i
  if !isIcon && data.extract 0 2 ≠ "BM".toUTF8 || data.size < i + h.size then refuse
  if !([12, 40, 52, 56, 108, 124].contains h.size || 16 ≤ h.size && h.size ≤ 64) || isIcon && h.size ≠ 40 then refuse
  if h.width < 0 || 65535 < h.width || h.height = -2 ^ 31 then refuse
  let isRight := match h.compression with
    | 0 => [1, 4, 8, 16, 24, 32].contains h.bits
    | 1 => h.bits = 8
    | 2 => h.bits = 4
    | 3 => [40, 52, 56, 108, 124].contains h.size && (h.bits = 16 || h.bits = 32)
    | _ => false
  if !isRight then refuse
  let (width, height) := (h.width.toNat, if isIcon then h.height.natAbs / 2 else h.height.natAbs)
  if mostPixels < width * height then refuse
  let behind := i + h.size + if h.compression = 3 && h.size = 40 then 12 else 0
  if data.size < behind then refuse
  if width = 0 || height = 0 then throw (.empty width height)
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

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L345-L373
/-- Fewer bits than 8 as Firefox makes 8 of them: again and again, the last time as many as there is room for. Of more it takes the 8 highest ones. -/
def repeated (length v : Nat) : (fuel room out : Nat) → Nat
  | 0, _, out => out
  | fuel + 1, room, out => if length < room then repeated length v fuel (room - length) (out ||| v <<< (room - length)) else out ||| v >>> (length - room)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L1032-L1179
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L1181-L1244
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L1246-L1280
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L1282-L1324
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L264-L304
/-- How it draws: everything is black that is missing at the end. Pixels that stand as they are and go beyond their row end the picture, unless it is only one, whose index is 0 and fills up a word. Alpha values count as they are, but not in the pixels of an icon that have 32 bits. -/
def way (isIcon : Bool) : Way where
  byte c v := (repeated c.length v 8 8 0).toUInt8
  waits mask := isIcon && mask = 0xff000000
  cuts depth count room last := depth = some .eight && count % 2 = 0 && count = room + 1 && last = 0
  rest? _ next _ := some (next, black)
  missing? := some black

/-- What a page has of a bitmap file: none when it is no image there. -/
def bitmap? (data : ByteArray) : Option Picture := match gecko data false with
  | .error why => why.picture?
  | .ok p => some (p.turned (p.draw (way false) data).1.pixels)

/-! ## Icons -/

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L202-L257
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L699-L747
/-- The size that Firefox finds in the bytes of an entry, before it decodes them. One with masks behind its header has a size, and no pixels. -/
def geckoSize? (own : ByteArray) : Option (Nat × Nat) :=
  if Ico.isPng own then (Images.Png.Browser.Firefox.open? own).map fun one => one.exif.way.size one.header.width one.header.height
  else match gecko own true with
    | .ok p => some (p.width, p.height)
    | .error (.empty width height) => if width = 0 || height = 0 then none else some (width, height)
    | .error .refused => none

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L435-L518
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L520-L602
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L604-L666
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsBMPDecoder.cpp#L248-L254
/-- The picture of a bitmap in the bytes of an entry. What they don't hold is black, as in a file. The mask counts where no alpha value isn't 0 and no run is a move, if they hold all of it. It begins behind as many bytes as the header says for the pixels, and
runs go on behind these, too. -/
def geckoEntry (own : ByteArray) (bytes : Nat) (size : Nat × Nat) : Picture :=
  let none_ := (Stop.empty size.1 size.2).picture?.getD default
  match gecko own true with
  | .error _ => none_
  | .ok p =>
    let h := headAt own 0
    let stop := p.start + if h.compression = 0 then strideOf p.width h.bits * p.height else h.imageSize
    if (p.width, p.height) ≠ size then none_ else
      let (out, _, _) := p.draw (way true) own
      let hasMask := !(out.hasAlpha || out.hasMoved) && stop + strideOf p.width 1 * p.height ≤ bytes
      p.turned (if hasMask then p.masked own stop out.pixels else out.pixels)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L108-L130
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L141-L200
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L259-L355
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsICODecoder.cpp#L357-L420
/-- The picture of an icon file in Firefox. Entries of 40 bytes or less, or that begin inside of the directory, are none. Where two have the same size or one says 0, the sizes come from their bytes, and those without any are left out; a file that ends
before the first 40 bytes of one of them, or inside of one that is a PNG file, is refused then. Of the others each one takes the place of the last one that was taken when it has as many bits and as many pixels at least, and that gives the size.

What is drawn is the entry nearest to this size, and it can be another one: of those with as many bits at least as the last one that was taken, one with fewer columns or rows is taken until there is none, as long as it isn't further from the size. One of another
size isn't shown. -/
def geckoIcon (data : ByteArray) : Option Picture := do
  guard (6 ≤ data.size)
  let f ← (Ico.read (⟨#[0, 0, data[2]!, 0]⟩ ++ data.extract 4 data.size)).toOption
  let all := f.entries.toList.filter fun e => 6 + 16 * f.entries.size ≤ e.imageOffset && 40 < e.bytesInRes
  let says := all.map fun e => (e, (e.size.width, e.size.height))
  let sizes := says.map (·.2)
  let isAsked := sizes.any (fun (w, h) => w = 0 || h = 0) || sizes.eraseDups.length < sizes.length
  guard (!isAsked || all.all fun e => e.imageOffset + (if Ico.isPng (f.bytes e) then e.bytesInRes else 40) ≤ data.size)
  let known := if isAsked then all.filterMap fun e => (geckoSize? (f.bytes e)).map (e, ·) else says
  let (_, size) ← known.foldl (init := none) fun (best : Option (Ico.Entry × Nat × Nat)) (e, w, h) => match best with
    | none => some (e, w, h)
    | some (own, w', h') => if own.bitCount ≤ e.bitCount && w' * h' ≤ w * h then some (e, w, h) else some (own, w', h')
  let far (w h : Nat) : Int := min ((w : Int) - size.1) ((h : Int) - size.2)
  let (e, drawn) ← known.foldl (init := none) fun (best : Option (Ico.Entry × Nat × Nat)) (e, w, h) => match best with
    | none => some (e, w, h)
    | some (own, w', h') =>
      let (last, d) := (far w' h', far w h)
      if own.bitCount ≤ e.bitCount && (last < 0 && last ≤ d || 0 ≤ d && d ≤ last) then some (e, w, h) else some (own, w', h')
  if drawn ≠ size then return (← (Stop.empty size.1 size.2).picture?)
  let own := f.bytes e
  if Ico.isPng own then
    match Images.Png.Browser.Firefox.film? own with
    | some film => if (film.still.width, film.still.height) = size then return film.still else (Stop.empty size.1 size.2).picture?
    | none => (Stop.empty size.1 size.2).picture?
  else return geckoEntry own e.bytesInRes size

/-- What a page has of an icon or a cursor file. -/
def icon? (data : ByteArray) : Option Picture := geckoIcon data

end Images.Bmp.Browser.Firefox
