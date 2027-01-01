/- Ported from WebKit, and under its license, which is in `spec-data/webkit/2413/LICENSE.md`. -/
import Images.Browser.Film
import Raster.Color.Lcms.Transform

/-!
# The colors of a picture in WebKit (spec 066 FR13, FR15)

WebKit at 89ba57fa has the system's Little CMS for a profile (`Raster.Lcms`), which changes colors that are multiplied by alpha already. It doesn't look at primaries or at the numbers of H.273.
-/

namespace Images.Browser.Webkit

open Raster
open Images.Bmp (argb)

-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/graphics/ImageBackingStore.h#L235-L246
/-- A color multiplied by its alpha, without what is behind the point (`premultipliedFlooring`, `fastDivideBy255` in `ImageBackingStore.h`). -/
def floored (c : UInt32) : UInt32 :=
  let a := c >>> 24
  let of (shift : UInt32) : UInt8 := ((c >>> shift &&& 255) * a / 255).toUInt8
  if a = 0 then 0 else if a = 255 then c else argb a.toUInt8 (of 16) (of 8) (of 0)

/-- What Little CMS makes of a color that is multiplied by alpha. -/
def change? (profile : ByteArray) : Option (UInt32 → UInt32) := (Lcms.way? profile).map fun way => onBytes way.apply

end Images.Browser.Webkit
