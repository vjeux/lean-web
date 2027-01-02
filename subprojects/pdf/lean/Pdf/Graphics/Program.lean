import Pdf.Graphics.Font
import Pdf.Graphics.ProgramParts

/-!
# The programs of fonts (ISO 32000-2, 9.9)

Which program a font has, which of them a kind of font can have (table 124), and what of an OpenType file is asked for it. Written from the sentences of 9.9.1 and of tables 124 and 125, each named by
its number.
-/

namespace Pdf

namespace Program

/-- What kind of font asks for a program: table 124 says of each program for which of them it is. -/
inductive Asked where
  /-- `Type1` and `MMType1`. -/
  | type1
  | trueType
  /-- `CIDFontType0`. -/
  | cidType0
  /-- `CIDFontType2`. -/
  | cidType2
deriving Repr, DecidableEq

/-- Whether the glyphs of a font are outlines of TrueType, and those of the others of Type 1 (table 124, rows 1 to 4; 9.9.1, 0x269d072b). -/
def Asked.isTrueType : Asked → Bool
  | .trueType | .cidType2 => true
  | .type1 | .cidType0 => false

/-! ## OpenType (9.9.1, table 124) -/

/-- The table of a font file with a tag, or nothing where it isn't there or has no bytes. -/
def table? (font : Fonts.Font) (tag : String) : Except Stop (Option Fonts.Bytes) := do
  return (← read (font.table? (.of tag))).filter (·.size ≠ 0)

/-- The subtables of `cmap`, by their platforms and encodings (9.6.5.4: 0x17271afd, 0xd35d2762; 9.9.1, 0xff186710). -/
def maps? (font : Fonts.Font) (cutsMaps : Bool) : Except Stop (Option Fonts.Cmap.Header) := do
  let some own ← table? font "cmap" | return none
  let own := if cutsMaps then .ofFile (cutMaps own.toByteArray) else own
  some <$> read (Fonts.Cmap.Header.read own)

/-- What stands for `hmtx` in a file that lacks it: each glyph begins where its points do, so that its origin is at 0, and goes nowhere. One that can't be read says so when it is asked for. -/
def bearings (glyphs : Fonts.TrueType.Glyphs) : Fonts.Read Fonts.Metrics :=
  let all := (List.range glyphs.numGlyphs).flatMap fun glyph =>
    let xMin : Int := (((glyphs.get glyph).toOption.join).map (·.header.xMin)).getD 0
    let low := (xMin % 65536).toNat
    [0, 0, (low / 256).toUInt8, (low % 256).toUInt8]
  Fonts.Metrics.ofHmtx (.ofFile all.toByteArray) glyphs.numGlyphs glyphs.numGlyphs

/-- A program with outlines of TrueType: `FontFile2`, or an OpenType file with a table `glyf` (table 124, rows 2 and 5).

It has to have `glyf`, `head`, `loca` and `maxp` (table 124: 0x9dc48bbb, 0x0ece2594; 9.9.1, 0xe12f327e), and for a simple font `cmap` beside them (0xff186710), which nothing asks for a CIDFont
(0x0092ae5c). The text names `hhea` and `hmtx` with them. Without these two every picture is still said by the other ones, and how far a glyph goes by `Widths` or `W` (9.2.4), so that what is shown
doesn't depend on them: such a file is shown, and its glyphs stand where their outlines have them. `cvt `, `fpgm` and `prep` are needed by instructions only (table 124, 0x774e4033), which nothing here follows.

`vhea` and `vmtx` are never read (0x2e8326d4). -/
def ofTrueType (font : Fonts.Font) (asked : Asked) (cutsMaps : Bool) : Except Stop Program := do
  for tag in ["glyf", "head", "loca", "maxp"] do
    if (← table? font tag).isNone then throw Font.wrong
  let some glyphs ← read font.glyphs? | throw Font.wrong
  let unitsPerEm := (← read font.head).unitsPerEm
  let maps ← maps? font cutsMaps
  if asked = .trueType && maps.isNone then throw Font.wrong
  let metrics ← if (← table? font "hhea").isSome && (← table? font "hmtx").isSome then some <$> read font.horizontalMetrics else pure none
  let source : Fonts.TrueType.Source := { glyphs, horizontal := ← metrics.getDM (read (bearings glyphs)), vertical? := none, variations? := none, instance_ := #[] }
  let names ← read font.names
  -- Of two glyphs with one name it is the first.
  let numbers : Thunk (Std.HashMap String Nat) := Thunk.mk fun _ =>
    (List.range glyphs.numGlyphs).foldl (init := {}) fun found glyph => match names glyph with
      | some name => if found.contains name then found else found.insert name glyph
      | none => found
  return { bare glyphs.numGlyphs unitsPerEm with
    mapped? := fun platform encoding code => do
      let some maps := maps | return none
      let some own ← read (maps.subtable? platform encoding) | return none
      let glyph ← read (own.find code)
      -- Glyph 0 of a subtable says that the code isn't there.
      return if glyph = 0 then none else some glyph
    hasMap := fun platform encoding => do
      let some maps := maps | return false
      return (← read (maps.subtable? platform encoding)).isSome
    postNamed? := fun name => .ok numbers.get[name]?
    isTrueType := true
    names := Thunk.mk fun _ => (List.range glyphs.numGlyphs).filterMap names
    outline? := fun glyph => upright ((Fonts.Outlines.trueType source).get glyph)
    width? := fun glyph => match metrics with
      | some metrics => read do return some (((← metrics.get glyph).advance : Rat) * 1000 / unitsPerEm)
      | none => .ok none }

/-- A program in an OpenType file (`FontFile3` with the subtype `OpenType`; table 124: 0xd0bb1f1c, 0x2408b05f; 9.9.1: 0xa233641f, 0x57285e6c).

- A TrueType font and a `CIDFontType2` have one with `glyf` (table 124, 0xe8553b89; 9.9.1: 0x24b82683, 0x611af2d8).
- A Type 1 font has one with `CFF ` whose Top DICT has no operators of a CIDFont, and a `CIDFontType0` one with `CFF `, with them or without (table 124: 0x9414ea5d, 0xe51bb76e; 9.9.1: 0x8dbae9ef,
  0x7122f0a4). The text wants a `cmap` beside it (table 124, 0x3375b7d9), which neither of them asks anything (9.6.5.2; 9.7.4.2), so one without it is shown.

All other tables that ISO/IEC 14496-22 wants can be missing (table 124, 0x8b08feb1). -/
def ofOpenType (font : Fonts.Font) (asked : Asked) (cutsMaps : Bool) : Except Stop Program := do
  if asked.isTrueType then return ← ofTrueType font asked cutsMaps
  let some own ← table? font "CFF " | throw Font.wrong
  let own ← read (Fonts.Cff.Table.read own)
  if asked = .type1 && own.isCid then throw Font.wrong
  -- How many units an em has is in `head`, and a file without that table has the matrix of its `CFF ` alone.
  ofCff own (← if (← table? font "head").isSome then some <$> (·.unitsPerEm) <$> read font.head else pure none)

/-! ## The program of a font -/

/-- The program in a file for a kind of font (table 124): each program is for the fonts that its row names, and another font with it is against the text (0x9f93a273, 0x31d4a4d2, 0xde0877ef,
0xbdcb72b5). A CFF font that stands by itself is one font and no more (9.9.1: 0x3a018584, 0x77b1c094), which `Cff.Table.read` asks for. Whether its outlines are
filled or stroked, only the text rendering mode says (0xa1d6502a, 0x76de10e2), and nothing here hands the program's own word on. A TrueType program is for a font of that type and for a CIDFont
(9.9.1, 0x269d072b). -/
def ofProgram (file : ProgramFile) (asked : Asked) (cutsMaps : Bool) : Except Stop Program := match file, asked with
  -- What a Type 1 program has in it, nobody reads yet.
  | .type1 .., .type1 => .error (.unsupported "Type 1 font programs (9.9.1, table 124, row 1)")
  | .trueType data, .trueType | .trueType data, .cidType2 => do ofTrueType (← read (Fonts.Font.ofFile data)) asked cutsMaps
  | .other "Type1C" data, .type1 => do
    let own ← read (Fonts.Cff.Table.read (.ofFile data))
    if own.isCid then throw Font.wrong else ofCff own
  | .other "CIDFontType0C" data, .cidType0 => do ofCff (← read (Fonts.Cff.Table.read (.ofFile data)))
  | .other "OpenType" data, asked => do ofOpenType (← read (Fonts.Font.ofFile data)) asked cutsMaps
  | .refused _, _ | _, _ => .error Font.wrong

/-- What a font without a program in the file stops with: whoever shows the page has another one for it (9.8.1, 0xda9a3b7a), and none of these is built. -/
def elsewhere (name : String) : Stop := .unsupported (if Font.isStandard (Font.withoutTag name).1 then "one of the standard 14 fonts (9.6.2.2)" else "a font that is not in the file (9.8.1)")

/-- The kind of a font, its name, and its program in the file. The glyphs of a Type 3 font are content streams, and nothing is asked of a program for it (9.6.4). -/
def partsOf : Font → Option (Asked × String × Option ProgramFile)
  | .simple font => some (match font.kind with | .type1 => .type1 | .trueType => .trueType, font.name, font.file)
  | .composite _ name _ file isTrueType .. => some (if isTrueType then .cidType2 else .cidType0, name, file)
  | .type3 _ => none

/-- The program of a font: its own, out of the file (9.9.1, 0xbb1b5578). One that isn't in the file is another font, which whoever shows the page has, and that isn't built: `.error (.unsupported …)`. With
`cutsMaps` a subtable of `cmap` that says too much of its length is read as far as it is there (`cutMaps`; `docs/open-points.md`). -/
def of (font : Font) (cutsMaps : Bool := false) : Except Stop Program := match partsOf font with
  | none => .ok (bare 0 1000)
  | some (asked, _, some file) => ofProgram file asked cutsMaps
  | some (_, name, none) => .error (elsewhere name)

/-- The program of a font for whoever only wants to know what a page says, which needs no outline. A font that isn't in the file stops nothing then: one of the standard fonts is found by its name
(table 109, 0xf954d479) and has its names and its widths (`Adobe.standard?`), and any other one has none of both. Neither does one whose program nobody reads yet. -/
def forText (font : Font) (cutsMaps : Bool := false) : Except Stop Program := match of font cutsMaps with
  | .error (.unsupported _) =>
    let name := ((partsOf font).map (·.2.1)).getD ""
    .ok (((Adobe.standard? (Font.withoutTag name).1).map (·.program)).getD (bare 0 1000))
  | own => own

end Program

end Pdf
