import Fonts.Characters
import Fonts.Glyph
import Fonts.Names
import Pdf.Adobe.Fonts

/-!
# Parts of the programs of fonts

What `Fonts` reads of CFF data and of an outline, asked as `Pdf.Program` has it, and what a program has at least. Which program a font has is in `Program`.
-/

namespace Pdf

namespace Program

/-- Why a font file can't be read. -/
def stopOf : Fonts.Fault → Stop
  | .broken _ | .version _ => .wrong ⟨0, .font⟩
  | .unsupported what => .unsupported what
  | .limit which => .limit which

/-- What the reader of a font format says. A program that doesn't keep to its own text is against this one, too (table 124: 0x0f96a4fe, 0xcc3bd194, 0xd77f1c6a, 0x992edd27). -/
def read {α : Type} (own : Fonts.Read α) : Except Stop α := own.mapError stopOf

/-- The path of an outline as a font has it: up is up there and in a PDF, and down in the paths of `Fonts`. -/
def upright (outline : Fonts.Read (Fonts.Outline Rat)) : Except Stop (Option Raster.Path) :=
  read do return some ((← (← outline).path).transform { d := -1 })

/-- What a program gives that has no `cmap` and no `post`. -/
def bare (glyphs : Nat) (unitsPerEm : Nat) : Program where
  glyphs
  matrix := ⟨1 / (unitsPerEm : Rat), 0, 0, 1 / (unitsPerEm : Rat), 0, 0⟩

/-- How many operators and numbers one glyph can have, with all that is in it. -/
def mostOperators : Nat := ({} : Fonts.OutlineOptions).mostOperators

/-- The width of a glyph by its charstring: that of the font, and for a charstring that has one how much more it is (Adobe #5177, 3.1). -/
def cffWidth (table : Fonts.Cff.Table) (glyph : Nat) : Fonts.Read Rat := do
  let own := (← table.font glyph).privateDict
  let number (operator : Nat) : Rat := ((own.get? operator).bind (·[0]?)).getD 0
  return match (← Fonts.Cff.glyphSteps table glyph mostOperators).width? with
    | some width => number Fonts.Cff.PrivateDict.nominalWidthX + width
    | none => number Fonts.Cff.PrivateDict.defaultWidthX

/-- By how much the glyphs of CFF data that stand by themselves are larger than in thousandths of an em: `Fonts` leaves the scale of a matrix in the Top DICT to `head`, which such data lack
(9.2.4, 0x5630b4b4). One in the Font DICT of a glyph is a part of its outline already. -/
def cffScale (table : Fonts.Cff.Table) (glyph : Nat) : Fonts.Read Rat := do
  let some numbers := table.top.get? Fonts.Cff.TopDict.FontMatrix | return 1
  if table.isCid && ((← table.font glyph).dict.get? Fonts.Cff.TopDict.FontMatrix).isSome then return 1
  return 1000 * (← Fonts.Cff.FontMatrix.ofNumbers numbers false).scale?.getD (1 / 1000)

/-- CFF data (9.6.2.1, 9.7.4.2): glyphs by their names, or by the numbers of characters in a font that has these. In an OpenType font `head` says how many units an em has, and otherwise
the matrix of the font, or nothing, and then it has 1000. -/
def ofCff (table : Fonts.Cff.Table) (ofHead : Option Nat := none) : Except Stop Program := do
  let unitsPerEm := ofHead.getD 1000
  let scale (glyph : Nat) : Fonts.Read Rat := if ofHead.isSome then return 1 else cffScale table glyph
  let numbers ← read table.charset
  let names : Array String ← if table.isCid then pure #[] else numbers.mapM fun number => read (table.string number)
  let codes ← read table.encoding
  return { bare table.charStrings.count unitsPerEm with
    named? := fun name => .ok (names.findIdx? (· == name))
    names := Thunk.mk fun _ => names.toList
    builtIn? := fun code => .ok ((codes[code.toNat]?).bind fun glyph => if glyph = 0 then none else names[glyph]?)
    ofCid? := fun character => numbers.findIdx? (· = character)
    hasCids := table.isCid
    outline? := fun glyph => do
      let own ← upright (Fonts.Cff.exactOutline table unitsPerEm glyph mostOperators)
      let scale ← read (scale glyph)
      return if scale = 1 then own else own.map (·.transform { a := scale, d := scale })
    width? := fun glyph => read do
      let across := ((← table.matrix? unitsPerEm glyph).map (·.a)).getD 1
      return some ((← cffWidth table glyph) * across * (← scale glyph) * 1000 / unitsPerEm) }

/-- A table `cmap` in which no subtable of format 4 says that it is longer than what is left of the table. By the text such a font is
broken; FreeType 2.15.0 and pdf.js of Firefox 162.0.2 take what is there (`docs/open-points.md`). -/
def cutMaps (table : ByteArray) : ByteArray :=
  let u16 (i : Nat) : Nat := 256 * (table[i]?.getD 0).toNat + (table[i + 1]?.getD 0).toNat
  (List.range (u16 2)).foldl (init := table) fun cut i =>
    let place := 65536 * u16 (8 + 8 * i) + u16 (10 + 8 * i)
    let left := table.size - place
    if u16 place = 4 && left < u16 (place + 2) then
      cut.extract 0 (place + 2) ++ ByteArray.mk #[(left / 256).toUInt8, (left % 256).toUInt8] ++ cut.extract (place + 4) cut.size
    else cut

end Program

end Pdf
