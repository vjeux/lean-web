/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. -/
import Images.Browser.Film
import Raster.Color.Qcms.Transform

/-!
# The colors of a picture in Firefox (spec 066 FR13, FR15)

Firefox 162.0.2 has a library of its own for profiles, qcms (`Raster.Qcms`), which changes colors before they are multiplied by alpha.
-/

namespace Images.Browser.Firefox

open Raster
open Images.Bmp (argb)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/gfx/2d/Swizzle.cpp#L577-L598
/-- A color whose bytes are multiplied by its alpha as a page gets it from a canvas (`UnpremultiplyChunkFallback` in `Swizzle.cpp`). -/
def divided (c : UInt32) : UInt32 :=
  let a := c >>> 24
  if a = 0 then 0 else
    let of (shift : UInt32) : UInt8 := (((c >>> shift &&& 255) * (0xFF00FF / a) + 0x8000) >>> 16).toUInt8
    argb a.toUInt8 (of 16) (of 8) (of 0)

/-- What qcms makes of a straight color. With a profile for gray this comes before all else, and otherwise behind the filter that puts colors between those of an interlaced image. -/
structure Change where
  isGray : Bool
  change : UInt32 → UInt32

/-- The same for a profile; none where there is no way, and then libpng corrects the gamma. -/
def Change.of? (profile : Qcms.Profile) : Option Change :=
  if profile.gray?.isSome then (Qcms.gray? profile).map fun f => ⟨true, onBytes fun v _ _ => let v := f v; (v, v, v)⟩
  else (Qcms.rgb? profile).map fun f => ⟨false, onBytes f⟩

end Images.Browser.Firefox
