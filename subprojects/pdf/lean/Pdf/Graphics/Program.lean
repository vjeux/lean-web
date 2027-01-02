import Pdf.Graphics.ProgramParts

/-!
# The programs of fonts (ISO 32000-2, 9.9)

Holes: to be written from the sentences of 9.9.1 and of tables 124 and 125.
-/

namespace Pdf

namespace Program

/-- The program of a font: its own, out of the file. One that isn't in the file is another font, which whoever shows the page has, and that isn't built: `.error (.unsupported …)`. With `cutsMaps` a
subtable of `cmap` that says too much of its length is read as far as it is there (`cutMaps`; `docs/open-points.md`). -/
def of (font : Font) (cutsMaps : Bool := false) : Except Stop Program := match font, cutsMaps with
  | _, _ => .error (.unsupported "the hole of 9.9")

/-- The program of a font for whoever only wants to know what a page says, which needs no outline. A font that isn't in the file stops nothing then: one of the standard fonts has its names and its widths
(`Adobe.standard?`), and any other one has none of both. -/
def forText (font : Font) (cutsMaps : Bool := false) : Except Stop Program := match font, cutsMaps with
  | _, _ => .error (.unsupported "the hole of 9.9")

end Program

end Pdf
