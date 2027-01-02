/- Ported from the crate `image` 0.25.10 with Chromium's patches and from Skia, and under their licenses, which are in `spec-data/image-crate/0.25.10/LICENSE.md` and `spec-data/skia/m159/LICENSE.md`. -/
import Images.Bmp.Browser.ImageReader
import Images.Png.Browser.Chromium

/-!
# What Chromium makes of bitmaps and icons (spec 066 FR6, FR9, FR15)

Chromium 159.0.8154.112 reads bitmaps with the crate `image` and its own patches (`codecs/bmp/decoder.rs`), behind Skia's `SkBmpRustCodec.cpp`, and icons as `ImageReader` has it, since `kRustyIcoFeature` is off.
-/

namespace Images.Bmp.Browser.Chromium

-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L132-L161
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L173-L229
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L271-L303
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L787-L804
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1057-L1078
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1081-L1145
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1235-L1277
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1280-L1303
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1408-L1536
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1551-L1568
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1577-L1616
/-- What the crate `image` reads of a file. A file that ends in its table is refused, and so is one whose profile isn't in it. Of a header of 40 to 108 bytes the first 40 are enough, and 56 for 32 bits without masks. The table counts for as many colors as
the header says also where the pixels begin in it. -/
def crate (data : ByteArray) : Except Stop Plan := do
  let refuse {α : Type} : Except Stop α := throw .refused
  let h := headAt data 14
  let known := [12, 40, 52, 56, 108, 124].contains h.size
  let needed := if !known || h.size = 12 || h.size = 124 then h.size else if h.size = 108 && h.bits = 32 && h.compression = 0 then 56 else 40
  if data.size < 14 + needed || !(known || isOs2 h.size) || data.extract 0 2 ≠ "BM".toUTF8 then refuse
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
  -- It looks for a table behind three masks or four also where the header has these in itself, and a page has no pixels of a file that ends in front of that place.
  let place := behind + if hasMasks && [40, 108, 124].contains h.size then (if h.compression = 6 then 16 else 12) else 0
  return { width, height, isTopDown := h.height < 0, form, table, start := if data.size < place then data.size else number data 10 4 }

-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L806-L820
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1646-L1705
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1707-L1763
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1766-L1813
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1816-L1882
-- From https://github.com/chromium/chromium/blob/320e043c27115e490236803d38a3bac84239eff5/third_party/rust/chromium_crates_io/vendor/image-v0_25/src/codecs/bmp/decoder.rs#L1884-L2119
/-- How it draws: a picture with runs has no alpha, and a pixel that nothing draws is black there, but for the rows that are not complete when the file ends. -/
def way : Way where
  byte c v := if 8 < c.length then (v >>> (c.length - 8)).toUInt8 else (Sample.mk v c.most).byte
  cuts _ _ _ _ := true
  ground := black
  rest? how _ row := if how = .whole then none else some (row, 0)

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkBmpRustCodec.cpp#L131-L172
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkBmpRustCodec.cpp#L468-L507
/-- What a page has of a bitmap file: none when it is no image there. -/
def bitmap? (data : ByteArray) : Option Picture := match crate data with
  | .error why => why.picture?
  | .ok p => some (p.turned (p.draw way data).1.pixels)

/-- What a page has of an icon or a cursor file. -/
def icon? (data : ByteArray) : Option Picture := iconOf true Images.Png.Browser.Chromium.entry? data

end Images.Bmp.Browser.Chromium
