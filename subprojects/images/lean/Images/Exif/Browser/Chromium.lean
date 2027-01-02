/- Ported from Skia and from Chromium, and under their licenses, which are in `spec-data/skia/m159/LICENSE.md` and `spec-data/chromium/159.0.8154.112/LICENSE.md`. -/
import Images.Exif.Browser.Entries

/-!
# Exif in Chromium (spec 066 FR7, FR15)

Skia reads it, and Blink says what its resolution is for.
-/

namespace Images.Exif.Browser

open Raster (Orientation)

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/rust/exif/exif_parse.rs#L133-L260
/-- The entries in the order in which they are looked at: Exif's own directory stands in the place of the first right pointer to it, and a second one is passed over. Every entry counts in both directories. -/
def walk (t : Tiff) (offset : Nat) : List Entry :=
  let first := entries t offset
  match first.span fun e => !(e.tag = 0x8769 && e.type = 4 && e.count = 1) with
  | (_, []) => first
  | (before, pointer :: behind) => before ++ ((t.number? pointer.place 4).elim [] (entries t)) ++ behind

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/rust/exif/exif_parse.rs#L20-L32
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/rust/exif/exif_parse.rs#L133-L288
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/image_decoder.cc#L101-L128
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/image_decoder.cc#L973-L983
/-- What a structure says in Chromium: of each entry the first one that is right. A size counts when it is the nearest one to that by the resolution, in binary32. -/
def chromium (data : ByteArray) (width height : Nat) : Said := match header? data with
  | none => {}
  | some (t, offset) =>
    let all := walk t offset
    let first? {α : Type} (tag : Nat) (value? : Entry → Option α) : Option α := all.findSome? fun e => if e.tag = tag && e.count = 1 then value? e else none
    let short? (e : Entry) : Option Nat := if e.type = 3 then t.number? e.place 2 else none
    let long? (e : Entry) : Option Nat := if e.type = 4 then t.number? e.place 4 else none
    -- What has nothing below its line is 0.
    let ratio? (e : Entry) : Option Float32 := if e.type = 5 then do
        let place ← t.number? e.place 4
        let (above, below) := (← t.number? place 4, ← t.number? (place + 4) 4)
        return if below = 0 then 0 else single above / single below
      else none
    let way := (first? 0x112 fun e => short? e >>= orientation?).getD {}
    -- `gfx::SizeF` takes no number of up to 8 times the distance from 1 to the next one, and `gfx::Size` none of 2^31 and more.
    let real (v : Float32) : Float32 := if 8 / 8388608 < v then v else 0
    let whole (n : Nat) : Nat := if n < 2 ^ 31 then n else 0
    let (x, y) := (real ((first? 0x11a ratio?).getD 0), real ((first? 0x11b ratio?).getD 0))
    let size (tag : Nat) : Nat := whole ((first? tag fun e => short? e <|> long? e).getD 0)
    let (w, h) := (size 0xa002, size 0xa003)
    let nearest (v : Float32) : Nat := min (real v).round.toUInt64.toNat (2 ^ 31 - 1)
    -- An element tells a page of no more pixels than this.
    let shown (n : Nat) : Nat := min n 33554431
    let counts := first? 0x128 short? = some 2 && x != 0 && y != 0 && w ≠ 0 && h ≠ 0 && nearest (single (width * 72) / x) = w && nearest (single (height * 72) / y) = h
    { way, size? := if counts && (w, h) ≠ (width, height) then some (way.size (shown w) (shown h)) else none }

end Images.Exif.Browser
