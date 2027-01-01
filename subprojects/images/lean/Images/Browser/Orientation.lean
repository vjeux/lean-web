/- Ported from Skia, and under its license, which is in `spec-data/skia/m159/LICENSE.md`. -/
import Images.Gen.Png.Values
import Raster.Bitmap

/-!
# Which way up Exif says that a picture is (spec 066 FR7, FR15)

What Chromium and Firefox take from the data of an `eXIf` chunk, by `SkExif.cpp` of Skia: the first entry for the orientation that has the right type and a number that there is.
-/

namespace Images.Browser

open Images.Gen.Png

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkExif.cpp#L97-L212
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L96-L238
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L335-L380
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

end Images.Browser
