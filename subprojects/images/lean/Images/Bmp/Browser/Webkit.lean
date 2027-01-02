import Images.Bmp.Browser.ImageReader
import Images.Png.Browser.Webkit

/-!
# What WebKit makes of bitmaps and icons (spec 066 FR6, FR9, FR15)

The reader of `ImageReader`, for both.
-/

namespace Images.Bmp.Browser.Webkit

/-- What a page has of a bitmap file: none when it is no image there. -/
def bitmap? (data : ByteArray) : Option Picture :=
  if data.size < 14 || data.extract 0 2 ≠ "BM".toUTF8 then none else match webkit false data 14 (number data 10 4) none with
    | .error why => why.picture?
    | .ok p => some (p.turned (p.draw (.webkit false) data).1.pixels)

/-- What a page has of an icon or a cursor file. -/
def icon? (data : ByteArray) : Option Picture := iconOf false (fun own _ => (Images.Png.Browser.Webkit.film? own).map (·.still)) data

end Images.Bmp.Browser.Webkit
