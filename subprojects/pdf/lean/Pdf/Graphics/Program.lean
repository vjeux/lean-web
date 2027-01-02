import Fonts.Characters
import Fonts.Glyph
import Fonts.Names
import Pdf.Adobe.Fonts

/-!
# The programs of fonts (ISO 32000-2, 9.9)

What `Fonts` reads of a font file in a PDF, asked as `Pdf.Program` has it. CFF data stand by themselves or are the table of an OpenType
font (table 124). A Type 1 font is a format of its own, which nothing reads yet.
-/

namespace Pdf

namespace Program

/-- Why a font file can't be read. -/
def stopOf : Fonts.Fault → Stop
  | .broken _ | .version _ => .wrong ⟨0, .font⟩
  | .unsupported what => .unsupported what
  | .limit which => .limit which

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

/-- The subtables of `cmap`, the names of `post`, and the widths of `hmtx`. A font in a PDF can lack what its dictionary says itself
(9.9.1), and each of these is read when somebody asks for it, so what nobody needs stops nothing. -/
def withTables (program : Program) (font : Fonts.Font) (cutsMaps : Bool) : Except Stop Program := do
  let maps := Thunk.mk fun _ => read do
    let some table ← font.table? (.of "cmap") | return none
    Fonts.ifKnown (Fonts.Cmap.Header.read (if cutsMaps then .ofFile (cutMaps table.toByteArray) else table))
  let subtable? (platform encoding : Nat) : Except Stop (Option Fonts.Cmap.Subtable) := do match ← maps.get with
    | some header => read (header.subtable? platform encoding)
    | none => return none
  let ofSymbols := Thunk.mk fun _ => subtable? 3 0
  let ofUnicode := Thunk.mk fun _ => subtable? 3 1
  let ofMacOs := Thunk.mk fun _ => subtable? 1 0
  let own? (platform encoding : Nat) : Except Stop (Option Fonts.Cmap.Subtable) := match platform, encoding with
    | 3, 0 => ofSymbols.get
    | 3, 1 => ofUnicode.get
    | 1, 0 => ofMacOs.get
    | _, _ => subtable? platform encoding
  let names := Thunk.mk fun _ => read font.names
  let metrics := Thunk.mk fun _ => read font.horizontalMetrics
  let hasMetrics := (← read (font.table? (.of "hmtx"))).isSome
  return { program with
    mapped? := fun platform encoding code => do match ← own? platform encoding with
      | some one => return (some (← read (one.find code))).filter (· ≠ 0)
      | none => return none
    hasMap := fun platform encoding => return (← own? platform encoding).isSome
    postNamed? := fun name => do
      let names ← names.get
      return (List.range program.glyphs).find? fun glyph => names glyph == some name
    -- 9.2.4, 0x5630b4b4: in thousandths, whatever an em of the program has.
    width? := fun glyph => if hasMetrics then do return some ((← read ((← metrics.get).get glyph)).advance * 1000 * program.matrix.a) else program.width? glyph }

/-- An OpenType font: with outlines of TrueType, or with a table `CFF `, whose glyphs are found as in CFF data that stand by themselves. -/
def ofSfnt (data : ByteArray) (cutsMaps : Bool) : Except Stop Program := do
  let font ← read (Fonts.Font.ofFile data)
  let outlines ← read font.outlines
  let unitsPerEm := (← read font.head).unitsPerEm
  match outlines with
  | .cff table unitsPerEm => (← ofCff table (some unitsPerEm)).withTables font cutsMaps
  | .trueType _ | .none _ =>
    let glyphs ← read font.numGlyphs
    { bare glyphs unitsPerEm with outline? := fun glyph => upright (outlines.get glyph) }.withTables font cutsMaps

/-- The program of a font (table 124; 9.9.1: 0xe12f327e, 0x77b1c094). One that is not in the file is another font, which whoever shows the
page has. With `cutsMaps` a subtable of `cmap` that says too much of its length is read as far as it is there. -/
def of (font : Font) (cutsMaps : Bool := false) : Except Stop Program :=
  let ofFile (name : String) : Option ProgramFile → Except Stop Program
    | none => .error (.unsupported (if Font.isStandard (Font.withoutTag name).1 then "one of the standard 14 fonts (9.6.2.2)"
      else "a font that is not in the file (9.8)"))
    | some (.type1 ..) => .error (.unsupported "Type 1 font programs (9.6.2, table 124)")
    | some (.trueType data) => ofSfnt data cutsMaps
    | some (.other "OpenType" data) => ofSfnt data cutsMaps
    | some (.other _ data) => do ofCff (← read (Fonts.Cff.Table.read (.ofFile data)))
  match font with
  | .simple font => ofFile font.name font.file
  | .composite _ name _ file .. => ofFile name file
  -- Its glyphs are content streams, and nothing asks for a program (9.6.4).
  | .type3 .. => .ok (bare 0 1000)

/-- The program of a font for whoever only wants to know what a page says, which no outline is needed for: one of the standard fonts that
the file lacks has only its names and its widths, and any other one that is not here none of both, so that its widths are those that the
file says itself (9.2.4, 9.6.2.2). -/
def forText (font : Font) (cutsMaps : Bool := false) : Except Stop Program := match of font cutsMaps with
  | .error (.unsupported _) => .ok <| match font with
    | .simple { name, file := none, .. } => ((Adobe.standard? (Font.withoutTag name).1).map (·.program)).getD (bare 0 1000)
    | _ => bare 0 1000
  | own => own.map fun program => { program with outline? := fun _ => .ok none }

end Program

end Pdf
