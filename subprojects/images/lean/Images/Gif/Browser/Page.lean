import Images.Gif.Browser.Chromium
import Images.Gif.Browser.Firefox
import Images.Gif.Browser.Webkit

/-!
# What browsers make of GIF files (spec 066 FR2, FR9, FR12, FR15)

Each of the three pinned browsers has its own module for it, as its source has it and as it was seen to do with 11,918 files of random blocks.
-/

namespace Images.Gif.Browser

open Images.Browser

/-- What a page has of a file: the picture that an element gives a canvas, its frames with their times, and how often they are played. None for a file that isn't shown. -/
def film? (profile : Profile) (data : ByteArray) : Option Film := match profile with
  | .chromium => Chromium.film? data
  | .firefox => Firefox.film? data
  | .webkit => Webkit.film? data

end Images.Gif.Browser
