import Images.Png.Browser.Chromium
import Images.Png.Browser.Firefox
import Images.Png.Browser.Webkit

/-!
# What browsers make of PNG files (spec 066 FR9, FR12, FR15)

PNG 3 leaves much of this to who reads: what becomes of a file that is damaged or cut (§13.1), how 16 bits become 8 (§13.12), how exactly the numbers become colors (§13.13), and with which arithmetic a frame lies on another (§11.3.6). Each of the three pinned browsers has its own module for it,
as its sources have it and as it was seen to do with 616 files of five projects.
-/

namespace Images.Png.Browser

open Images.Browser

/-- What a page has of a file: none when it is no image there. -/
def film? (profile : Profile) (data : ByteArray) : Option Film := match profile with
  | .chromium => Chromium.film? data
  | .firefox => Firefox.film? data
  | .webkit => Webkit.film? data

/-- The static image of a file, without an animation. -/
def still? (profile : Profile) (data : ByteArray) : Option Images.Bmp.Picture := match profile with
  | .chromium => (Chromium.open? data).map fun
    | .inl own => own.still
    | .inr (width, height) => { width, height, pixels := .replicate (width * height) 0 }
  | .firefox => (Firefox.open? data).map (·.still)
  | .webkit => (Webkit.open? data).map (·.still)

end Images.Png.Browser
