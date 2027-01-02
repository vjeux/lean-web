-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `post`: names of glyphs, and the underline

How the table is stored (the page `post` of the OpenType specification). Versions 1.0 and 3.0 end after the header.
-/

namespace Fonts.Post

/-- What every version begins with. A line below is as thick as the underscore, and as a line through the text, which `OS/2` has
(`post/Header/6`). -/
record PostHeader in "post" "Header" where
  version : Version16Dot16 known 1, 2, 3
  italicAngle : Fixed
  underlinePosition : FWORD
  underlineThickness : FWORD
  isFixedPitch : uint32
  minMemType42 : uint32
  maxMemType42 : uint32
  minMemType1 : uint32
  maxMemType1 : uint32

/-- What follows in version 2.0: for each glyph a number, up to 257 of a standard name, and above that of a string in `stringData`.
`numGlyphs` is that of `maxp` (`post/Version 2.0/1`), and the table is read by its own. -/
record PostNames in "post" "Version 2.0" where
  numGlyphs : uint16
  glyphNameIndex : uint16[numGlyphs]
  stringData "stringData[variable]" : uint8[..]

/-- What follows in version 2.5: how far the standard name of each glyph is from its own number. -/
record PostOffsets in "post" "Version 2.5" where
  numGlyphs : uint16
  offset : int8[numGlyphs]

end Fonts.Post
