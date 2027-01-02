import Pdf.Graphics.Machine

/-!
# Glyphs that are content streams (ISO 32000-2, 9.6.4 and table 111)

To be written from the sentences of 9.6.4 and of table 111. What the interpreter asks for stands here with its type, and stops until then.
-/

namespace Pdf

open Raster (Transform)

/-- How a glyph description is run. -/
structure GlyphRun where
  resources : Dictionary
  /-- The graphics state in which it begins. -/
  state : GraphicsState
  /-- Whether operators for colors say nothing in it from the beginning on (`Machine.isUncolored`). -/
  isUncolored : Bool
  data : ByteArray

namespace Machine

/-- How the glyph description that a string asks for is run, or nothing where nothing of it is shown. `matrix` leads from glyph space to the device. -/
def glyphRun? (_context : Context) (_machine : Machine) (_font : Font) (_stream : Object) (_matrix : Transform) : Except Stop (Option GlyphRun) :=
  .error (.unsupported "Type 3 glyphs (9.6.4)")

/-- `d0` and `d1`. -/
def glyphOperator (_context : Context) (_machine : Machine) (_operator : String) (_operands : List Object) : Except Stop Machine := .error (.unsupported "Type 3 glyphs (table 111)")

end Machine

end Pdf
