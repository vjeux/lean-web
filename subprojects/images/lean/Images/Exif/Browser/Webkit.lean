/- Ported from WebKit, and under its licenses, which are in `spec-data/webkit/2413/LICENSE.md`. -/
import Images.Exif.Browser.Entries

/-!
# Exif in WebKit (spec 066 FR7, FR15)
-/

namespace Images.Exif.Browser

open Raster (Orientation)

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L128-L199
/-- Which way up a picture is in WebKit: the first entry for it with one `SHORT` counts, also where it says nothing, and only the first directory is looked at. None when there is no such entry. -/
def webkit? (data : ByteArray) : Option Orientation := do
  let (t, offset) ← header? data
  let e ← (entries t offset).find? fun e => e.tag = 0x112 && e.type = 3 && e.count = 1
  return ((t.number? e.place 2).bind orientation?).getD {}

end Images.Exif.Browser
