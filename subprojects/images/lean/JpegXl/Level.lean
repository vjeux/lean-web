import JpegXl.Header

/-!
# Levels (ISO/IEC 18181-1, annex M)

A file promises a level, 5 or 10, and with that how much it asks of a decoder: `Level` has the bounds. Here is what an image says before its frames; those of a frame are looked at where it is read.
-/

namespace JpegXl

/-- Whether an image is inside of the bounds, by its headers. -/
def Level.allows (own : Level) (image : Image) : Bool :=
  image.size.width * image.size.height ≤ own.area && image.size.width ≤ own.side && image.size.height ≤ own.side && image.extra.size ≤ own.extra &&
    image.depth.bits ≤ own.bits && image.extra.all (fun one => one.depth.bits ≤ own.bits && (own.hasBlack || !(one.kind matches .black))) && (image.isNarrow || !own.isNarrow)

end JpegXl
