-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `loca`, and the header of a description in `glyf`

The rest of a description has no size that could be said before it is read: `Fonts.TrueType.Glyph` does that.
-/

namespace Fonts

/-- The locations of the glyphs, short form: an offset is stored divided by 2. It is one of `glyf`, another table. -/
record LocaShort (numGlyphs : Nat) in "loca" "Short format" where
  offsets : Offset16[numGlyphs + 1]

/-- The locations of the glyphs, long form, in `glyf` too. -/
record LocaLong (numGlyphs : Nat) in "loca" "Long format" where
  offsets : Offset32[numGlyphs + 1]

/-- The start of every description. Zero contours or more: a simple glyph; less than zero: a composite one, with -1 (`glyf/Glyph Header/2`),
and any other such number is read as well. -/
record GlyphHeader in "glyf" "Glyph Header" where
  numberOfContours : int16
  xMin : int16
  yMin : int16
  xMax : int16
  yMax : int16

end Fonts
