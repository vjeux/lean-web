import Pdf.Graphics.Program

/-!
# The programs of fonts as the viewers of browsers take them (spec 070 FR4, FR17)

Table 124 says for which fonts a program is and under which key it stands. Both viewers go by what the program is itself: they take the first of `FontFile`, `FontFile2` and `FontFile3` that is there, whatever
`Subtype` says, and look at its first bytes ([`cfx_face.cpp`](https://pdfium.googlesource.com/pdfium/+/0e1e2a6f7b72d979f6771d922c61c3c52323632a/core/fxge/cfx_face.cpp) with FreeType, and
`getFontFileType` in [`fonts.js`](https://github.com/mozilla/pdf.js/blob/fc0822a07/src/core/fonts.js)). So what the text refuses is shown in every profile (`docs/spec-issues/pdf-fonts-against-the-text.md`).
-/

namespace Pdf

namespace Program

/-- The tables without which neither viewer reads a program with outlines of TrueType. -/
def needed : List String := ["glyf", "head", "hhea", "hmtx", "loca", "maxp"]

/-- A program by what it is itself, or nothing for one that neither viewer can read. In Chromium's viewer CFF data in an OpenType file have no characters by numbers: FreeType looks for these only in
data that stand by themselves. -/
def byContent? (viewer : Profile) (data : ByteArray) (cutsMaps : Bool) : Except Stop (Option Program) := do
  let front := (data.extract 0 4).toList
  let isSfnt := [[0, 1, 0, 0], "true".toUTF8.toList, "OTTO".toUTF8.toList].contains front
  if isSfnt then
    let .ok font := Fonts.Font.ofFile data | return none
    if (← table? font "CFF ").isSome then
      let own ← ofOpenType font .cidType0 cutsMaps
      return some (if viewer = .chromium then { own with hasCids := false } else own)
    for tag in needed do if (← table? font tag).isNone then return none
    return some (← ofTrueType font .cidType2 cutsMaps)
  if front.take 2 == "%!".toUTF8.toList || front.take 2 == [128, 1] then throw (.unsupported "Type 1 font programs (9.9.1, table 124, row 1)")
  match Fonts.Cff.Table.read (.ofFile data) with
  | .ok table => return some (← ofCff table)
  | .error _ => return none

/-- The program of a font on a screen: what it is itself, with what the text refuses it for. One that can't be read is another font's for a font of single bytes, and for a composite one nothing is shown. -/
def onScreen (viewer : Profile) (file : ProgramFile) (asked : Asked) (cutsMaps : Bool) : Except Stop Program := do
  let (data, byText) := match file with
    | .refused data => (data, Except.error Font.wrong)
    | .type1 data .. | .trueType data | .other _ data => (data, ofProgram file asked cutsMaps)
  let refused := match byText with | .error (.wrong fault) => some (.wrong fault) | _ => none
  match ← byContent? viewer data cutsMaps with
  | some own => return { own with refused }
  | none => if asked matches .cidType0 | .cidType2 then return { bare 0 1000 with refused := none } else throw (.unsupported "another font in place of one that can't be read (9.8.1)")

/-- The program of a font, on a screen or for another device (`Program.of`). -/
def for? (font : Font) (cutsMaps : Bool := false) : Except Stop Program := match font.viewer?, partsOf font with
  | some viewer, some (asked, _, some file) => onScreen viewer file asked cutsMaps
  | _, _ => of font cutsMaps

/-- The same for whoever only wants to know what a page says (`Program.forText`). -/
def saidBy (font : Font) (cutsMaps : Bool := false) : Except Stop Program := match for? font cutsMaps with
  | .error (.unsupported _) => forText font cutsMaps
  | own => own

end Program

end Pdf
