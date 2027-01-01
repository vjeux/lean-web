import Images.Bmp.Browser.Chromium
import Images.Bmp.Browser.Firefox
import Images.Bmp.Browser.Webkit

/-!
# What browsers make of bitmaps and icons (spec 066 FR6, FR9, FR15)

Each of the three pinned browsers has its own module for it, as its source has it and as it was seen to do with the 398 files of the suite `images/bmp`.
-/

namespace Images.Bmp.Browser

open Images.Browser (Profile)

/-- What a page has of a bitmap file: none when it is no image there. -/
def bitmap? (profile : Profile) (data : ByteArray) : Option Picture := match profile with
  | .chromium => Chromium.bitmap? data
  | .firefox => Firefox.bitmap? data
  | .webkit => Webkit.bitmap? data

/-- What a page has of an icon or a cursor file. -/
def icon? (profile : Profile) (data : ByteArray) (limits : Limits := usual) : Option Picture := match profile with
  | .chromium => Chromium.icon? data limits
  | .firefox => Firefox.icon? data limits
  | .webkit => Webkit.icon? data limits

end Images.Bmp.Browser
