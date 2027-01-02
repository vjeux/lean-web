import Pdf.Graphics.FontParts

/-!
# Where the program of a font is (ISO 32000-2, 9.8.1, 9.9.1; tables 120, 124 and 125)

A hole: to be written from these sentences.
-/

namespace Pdf

/-- The program that a font descriptor leads to, or nothing where it has none. -/
def ProgramFile.read? (_place : Place) (_descriptor : Dictionary) (_limits : Limits) : Except Stop (Option ProgramFile) := .error (.unsupported "the hole of 9.8.1")

end Pdf
