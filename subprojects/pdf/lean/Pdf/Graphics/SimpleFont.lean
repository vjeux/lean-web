import Pdf.Graphics.FontParts

/-!
# Fonts whose codes are single bytes (ISO 32000-2, 9.6)

To be written from the sentences of 9.6.4, 9.6.5.1 to 9.6.5.4 and of tables 109 to 111. What the other modules ask for stands here with its type, and stops until then.
-/

namespace Pdf

open Raster (Transform)

/-- A Type 1 or TrueType font. Other modules read these fields; the rest is for this module alone. -/
structure SimpleFont where
  name : String
  descriptor : Descriptor
  file : Option ProgramFile
deriving Inhabited

/-- From the font's dictionary, whose `Subtype` is `Type1`, `MMType1` or `TrueType`, with what its `FontDescriptor` and its `ToUnicode` are. -/
def SimpleFont.read (_place : Place) (_subtype : String) (_entries : Dictionary) (_descriptor : Descriptor) (_file : Option ProgramFile) (_toUnicode : Option CMap) : Except Stop SimpleFont :=
  .error (.unsupported "simple fonts (9.6.5)")

/-- What a code shows. -/
def SimpleFont.shown (_font : SimpleFont) (_program : Program) (_unicode : Font.GlyphList) (_code : UInt8) : Except Stop Font.Shown := .error (.unsupported "simple fonts (9.6.5)")

/-- A Type 3 font. Other modules read these fields; the rest is for this module alone. -/
structure Type3Font where
  matrix : Transform
  resources : Option Dictionary
deriving Inhabited

/-- From the font's dictionary, whose `Subtype` is `Type3`, with what its `ToUnicode` is. -/
def Type3Font.read (_place : Place) (_entries : Dictionary) (_toUnicode : Option CMap) : Except Stop Type3Font := .error (.unsupported "Type 3 fonts (9.6.4)")

/-- What a code shows. -/
def Type3Font.shown (_font : Type3Font) (_unicode : Font.GlyphList) (_code : UInt8) : Except Stop Font.Shown := .error (.unsupported "Type 3 fonts (9.6.4)")

end Pdf
