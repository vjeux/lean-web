import Pdf.Adobe.Gen.Metrics
import Pdf.Gen.Data.Fonts
import Pdf.Graphics.Font

/-!
# The 14 standard fonts (ISO 32000-2, 9.6.2.2)

A file can name one of these without having it, and before PDF 2.0 also without saying how wide its glyphs are. So a viewer has to know
that by itself, from Adobe's metrics (0xa2784ef3, 0x1d42e9a0). What their glyphs look like is each viewer's own (spec 070 FR11).
-/

namespace Pdf.Adobe

/-- The names of glyphs with a width for each. -/
def widthsOf (font : Gen.StandardFont) : List (String × Nat) :=
  (font.names.splitOn " ").zip font.widths

/-- What is known of one of the fonts: its name, the names of its glyphs, how wide each is, and the names that codes have in the two fonts
with an encoding of their own (D.5, D.6). -/
structure StandardMetrics where
  names : Array String
  numbers : Std.HashMap String Nat
  widths : Array Nat
  /-- How high and how low its letters go; 0 for the two fonts without any. -/
  ascender : Int
  descender : Int
  builtIn : List Character

def metricsOf (font : Gen.StandardFont) : StandardMetrics :=
  let all := widthsOf font
  { names := (all.map (·.1)).toArray, numbers := .ofList (all.mapIdx fun i (name, _) => (name, i)), widths := (all.map (·.2)).toArray
    ascender := font.ascender, descender := font.descender
    builtIn := match font.name with | "Symbol" => Pdf.Gen.symbolCharacters | "ZapfDingbats" => Pdf.Gen.zapfDingbats | _ => [] }

def standard : List (String × StandardMetrics) := Gen.standardFonts.map fun font => (font.name, metricsOf font)

/-- What a file would find in the program of one of the fonts, without the outlines. Those with letters have `StandardEncoding` in them (table D.1, 0x0bbad8cf). -/
def StandardMetrics.program (font : StandardMetrics) : Program where
  named? name := .ok font.numbers[name]?
  builtIn? code := .ok (if font.builtIn.isEmpty then Font.nameIn? "StandardEncoding" code.toNat else (font.builtIn.find? (·.code == code.toNat)).map (·.name))
  glyphs := font.names.size
  width? glyph := .ok (font.widths[glyph]?.map fun width => (width : Rat))
  ascent := font.ascender
  descent := font.descender
  matrix := ⟨1 / 1000, 0, 0, 1 / 1000, 0, 0⟩

/-- The font that a name means, if it is one of the fourteen. -/
def standard? (name : String) : Option StandardMetrics := if Font.isStandard name then standard.lookup name else none

/-- spec 070 FR11: Adobe has metrics for exactly the 14 fonts of 9.6.2.2, with as many widths as glyphs, and among these all characters of
annex D for each: those of D.2 for the fonts with letters (D.1, 0x7dd54f77), and those of D.5 and D.6 for the other two. -/
def all_have_their_metrics : Bool :=
  (Gen.standardFonts.map (·.name)).mergeSort == Pdf.Gen.standardFonts.mergeSort && standard.length == 14
    && Gen.standardFonts.all (fun font => (font.names.splitOn " ").length == font.widths.length)
    && standard.all (fun (_, font) =>
      let named := if font.builtIn.isEmpty then Pdf.Gen.latinCharacters.map (·.name) else font.builtIn.map (·.name)
      named.all font.numbers.contains)
    && (standard? "Helvetica").any (fun font => (font.program.named? "A").toOption.join.any fun glyph =>
      (font.program.width? glyph).toOption.join == some 667)
    && (standard? "Symbol").any (fun font => (font.program.builtIn? 0x61).toOption.join == some "alpha") && (standard? "Arial").isNone
    && (standard? "Times-Roman").any (fun font => (font.program.builtIn? 0x27).toOption.join == some "quoteright")

#guard all_have_their_metrics

end Pdf.Adobe
