import Pdf.Graphics.FontParts
import Pdf.Number
import Pdf.Profile

/-!
# How the viewers of browsers read fonts whose codes are single bytes (spec 070 FR4, FR17)

What ISO 32000-2 says of these fonts is in `SimpleFont`. Both viewers go other ways here, also with files that keep to the text, and both read files that don't. Each way was found by the
viewer's answers to the examples of 9.5 and 9.6 and then read in its source:

- PDFium 8154, [`cpdf_simplefont.cpp`](https://pdfium.googlesource.com/pdfium/+/0e1e2a6f7b72d979f6771d922c61c3c52323632a/core/fpdfapi/font/cpdf_simplefont.cpp),
  [`cpdf_facebasedsimplefont.cpp`](https://pdfium.googlesource.com/pdfium/+/0e1e2a6f7b72d979f6771d922c61c3c52323632a/core/fpdfapi/font/cpdf_facebasedsimplefont.cpp),
  [`cpdf_truetypefont.cpp`](https://pdfium.googlesource.com/pdfium/+/0e1e2a6f7b72d979f6771d922c61c3c52323632a/core/fpdfapi/font/cpdf_truetypefont.cpp),
  [`cpdf_type1font.cpp`](https://pdfium.googlesource.com/pdfium/+/0e1e2a6f7b72d979f6771d922c61c3c52323632a/core/fpdfapi/font/cpdf_type1font.cpp) and
  [`cpdf_type3font.cpp`](https://pdfium.googlesource.com/pdfium/+/0e1e2a6f7b72d979f6771d922c61c3c52323632a/core/fpdfapi/font/cpdf_type3font.cpp).
- pdf.js 7.0.182, [`evaluator.js`](https://github.com/mozilla/pdf.js/blob/fc0822a07/src/core/evaluator.js) (`extractDataStructures`, `extractWidths`) and
  [`fonts.js`](https://github.com/mozilla/pdf.js/blob/fc0822a07/src/core/fonts.js) (`readCmapTable`, `checkAndRepair`) and
  [`fonts_utils.js`](https://github.com/mozilla/pdf.js/blob/fc0822a07/src/core/fonts_utils.js) (`type1FontGlyphMapping`).
- FreeType 2.15.0, [`src/psnames/psmodule.c`](https://github.com/freetype/freetype/blob/VER-2-15-0/src/psnames/psmodule.c), for the characters that PDFium finds by the names of glyphs.
-/

namespace Pdf

/-- What the dictionary of such a font has, as both viewers read it: nothing in it is an error, and what isn't of its kind isn't there. -/
structure LooseFont where
  /-- The name that `Encoding` is, or that its `BaseEncoding` is. -/
  named : Option String := none
  isDictionary : Bool := false
  changes : List (Nat × String) := []
  /-- `FirstChar` and `LastChar`, 0 where they aren't there. -/
  first : Int := 0
  last : Int := 0
  /-- `Widths` with nothing for what is no number. -/
  widths : Option (List (Option Rat)) := none
  missingWidth : Option Rat := none
  /-- `Flags` of the descriptor, if it is there. -/
  flags : Option Nat := none
  hasToUnicode : Bool := false
  /-- The name of the font, for the widths that Firefox's viewer takes for one without any. -/
  baseFont : String := ""
deriving Inhabited

namespace LooseFont

/-- `Differences` (pdf.js, `extractDataStructures`; PDFium, `LoadDifferences`): names before a number count from 0, and of two for a code the last one counts. A number with a fraction is
cut. -/
def changesOf (place : Place) (items : List Object) : List (Nat × String) :=
  (items.foldl (init := ((0 : Int), ([] : List (Nat × String)))) fun (next, found) item => match place.follow item with
    | .name name => (next + 1, if 0 ≤ next then (next.toNat, name) :: found else found)
    | item => match item.number? with
      | some number => (Int.tdiv number.num number.den, found)
      | none => (next, found)).2

def read (place : Place) (entries : Dictionary) : LooseFont :=
  let get (key : String) : Option Object := (place.find? entries key).map place.follow
  let descriptor := ((get "FontDescriptor").map Object.entries).getD []
  let inDescriptor (key : String) : Option Object := (place.find? descriptor key).map place.follow
  let whole (object : Option Object) : Int := ((object.bind Object.number?).map fun x => Int.tdiv x.num x.den).getD 0
  let name? : Option Object → Option String | some (.name name) => some name | _ => none
  let own : LooseFont := {
    first := whole (get "FirstChar"), last := whole (get "LastChar")
    widths := match get "Widths" with | some (.array items) => some (items.map fun item => (place.follow item).number?) | _ => none
    missingWidth := (inDescriptor "MissingWidth").bind Object.number?
    flags := (inDescriptor "Flags").bind Object.flags?
    hasToUnicode := (get "ToUnicode").isSome, baseFont := (name? (get "BaseFont")).getD "" }
  match get "Encoding" with
  | some (.name name) => { own with named := some name }
  | some (.dictionary encoding) =>
    let get (key : String) : Option Object := (place.find? encoding key).map place.follow
    { own with named := name? (get "BaseEncoding"), isDictionary := true
               changes := match get "Differences" with | some (.array items) => changesOf place items | _ => [] }
  | _ => own

def isSymbolic (font : LooseFont) : Bool := (font.flags.getD 0).testBit 2
def isNonsymbolic (font : LooseFont) : Bool := (font.flags.getD 0).testBit 5

def changed? (font : LooseFont) (code : UInt8) : Option String := font.changes.lookup code.toNat

/-- The names of an encoding as both viewers have them: `MacRomanEncoding` with the characters that Mac OS has beside those of annex D, and with the sign for any currency in its place. -/
def nameIn? (encoding : String) (code : Nat) : Option String :=
  if encoding == "MacRomanEncoding" then ((Gen.macOsRomanAdditions.find? fun one => one.code == code && one.name != "Euro").map (·.name)) <|> Font.nameIn? encoding code
  else Font.nameIn? encoding code

/-- The digits of a name such as `uni03B1` or `u1F600`, where both viewers know it: four behind `uni`, and four to six behind `u`, with large letters. -/
def spelled? (name : String) : Option Nat :=
  let value? (digits : List Char) : Option Nat := digits.foldlM (init := 0) fun n c =>
    if c.isDigit then some (16 * n + (c.toNat - '0'.toNat)) else if 'A' ≤ c && c ≤ 'F' then some (16 * n + (c.toNat - 'A'.toNat + 10)) else none
  let of (digits : List Char) : Option Nat := if 4 ≤ digits.length && digits.length ≤ 6 then value? digits else none
  match name.toList with
  | 'u' :: 'n' :: 'i' :: digits => if digits.length = 4 then value? digits else none
  | 'u' :: digits => of digits
  | _ => none



/-! ## Chromium -/

namespace Chromium

/-- Characters that FreeType finds by the name of another one, where no glyph has a name of their own (2.15.0, `src/psnames/psmodule.c`, `ft_extra_glyph_unicodes`). -/
def extraNames : List (Nat × String) := [(0x0394, "Delta"), (0x03A9, "Omega"), (0x2215, "fraction"), (0x00AD, "hyphen"), (0x02C9, "macron"), (0x03BC, "mu"), (0x2219, "periodcentered"),
  (0x00A0, "space"), (0x021A, "Tcommaaccent"), (0x021B, "tcommaaccent")]

/-- The character of a name; what stands behind a point in it says only which of its forms is meant. -/
def character? (unicode : Font.GlyphList) (name : String) : Option Nat :=
  let own := match name.toList.span (· != '.') with | ([], _) => name | (front, _) => String.ofList front
  spelled? own <|> unicode.named? own

/-- The glyph with a name, in `post` or in CFF data. -/
def glyphNamed? (program : Program) (name : String) : Except Stop (Option Nat) := do match ← program.named? name with
  | some glyph => return some glyph
  | none => program.postNamed? name

/-- The glyph that a program has for a character by the names of its glyphs: FreeType makes a subtable for Unicode of them where the program has none. A glyph that is only a form of the character,
such as `alpha.alt`, stands for it where there is no other one. -/
def ofCharacter? (program : Program) (unicode : Font.GlyphList) (character : Nat) : Except Stop (Option Nat) := do
  let digits := (Nat.toDigits 16 character).map Char.toUpper
  let digits := List.replicate (4 - digits.length) '0' ++ digits
  let spelled := [String.ofList ('u' :: 'n' :: 'i' :: digits), String.ofList ('u' :: digits)]
  let forms := Thunk.mk fun _ => (program.names.get.find? fun name => character? unicode name == some character).toList
  match ← (unicode.namesOf character ++ spelled ++ (extraNames.lookup character).toList).findSomeM? (glyphNamed? program) with
  | some glyph => return some glyph
  | none => forms.get.findSomeM? (glyphNamed? program)

/-- The encoding that the codes of a font have, before `Differences` (`LoadPDFEncoding`); nothing for that of the program. -/
def base? (font : LooseFont) (isSfnt isInFile : Bool) : Option String :=
  let own : Option String := if font.isSymbolic || !isInFile then none else some "StandardEncoding"
  let known : Option String := font.named.bind fun name => if ["WinAnsiEncoding", "MacRomanEncoding", "MacExpertEncoding", "PDFDocEncoding"].contains name then some name else none
  let known := if known == some "MacExpertEncoding" && (!font.isDictionary || isSfnt) then some "WinAnsiEncoding" else known
  let found := known <|> own
  if font.isDictionary && (isSfnt || !isInFile) then found <|> some "StandardEncoding" else found

def named? (font : LooseFont) (base : Option String) (code : UInt8) : Option String :=
  font.changed? code <|> base.bind fun base =>
    if base == "PDFDocEncoding" then (Gen.latinCharacters.find? (·.pdfDoc == some code.toNat)).map (·.name) else nameIn? base code.toNat



/-- Which subtable of `cmap` names lead to (`DetermineCharmapType`). -/
inductive Map where
  | unicode (platform encoding : Nat)
  /-- The one that FreeType makes of the names in `post`. -/
  | names
  | macOs
  | symbols
  | other

def mapOf (font : LooseFont) (program : Program) (unicode : Font.GlyphList) : Except Stop Map := do
  if ← program.hasMap 3 1 then return .unicode 3 1
  let hasSymbols ← program.hasMap 3 0
  if !hasSymbols then
    for (platform, encoding) in [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (3, 10)] do
      if ← program.hasMap platform encoding then return .unicode platform encoding
    if program.names.get.any fun name => (character? unicode name).isSome then return .names
  let hasMacOs ← program.hasMap 1 0
  return if hasMacOs && (font.isNonsymbolic || !hasSymbols) then .macOs else if hasSymbols then .symbols else .other

def ofSymbols? (program : Program) (code : Nat) : Except Stop (Option Nat) := [0, 0xF000, 0xF100, 0xF200].findSomeM? fun high => program.mapped? 3 0 (high + code)

/-- The glyph of a number in the subtable. -/
def Map.find? (map : Map) (program : Program) (unicode : Font.GlyphList) (code : Nat) : Except Stop (Option Nat) := match map with
  | .unicode platform encoding => program.mapped? platform encoding code
  | .names => ofCharacter? program unicode code
  | .macOs => program.mapped? 1 0 code
  | .symbols => program.mapped? 3 0 code
  | .other => .ok none

/-- The code of a character in Mac OS's Roman encoding, without those that annex D doesn't have. -/
def macOsCode? (unicode : Font.GlyphList) (character : Nat) : Option Nat :=
  ((Gen.latinCharacters.filter fun one => one.macRoman.isSome && unicode.named? one.name == some character).filterMap (·.macRoman)).min?

/-- The glyph of a code in a Type 1 font (`CPDF_Type1Font::LoadGlyphMap`), 0 for a name that the program doesn't have. A code without a name has none in a font that isn't symbolic: a viewer
shows what another font has for it then (`docs/open-points.md`). A font of a kind that nobody knows is read so, too, whatever its program is. -/
def type1Glyph? (font : LooseFont) (program : Program) (unicode : Font.GlyphList) (code : UInt8) : Except Stop (Option Nat) := do
  let map ← mapOf font program unicode
  match named? font (base? font program.isTrueType true) code with
  | none => if !font.isSymbolic then return none else match ← program.builtIn? code with
    | some name => program.named? name
    | none => return some ((← map.find? program unicode code.toNat).getD 0)
  | some name =>
    if let some glyph ← glyphNamed? program name then return some glyph
    if font.isSymbolic then return some 0
    if name == ".notdef" || name == "space" then return none
    match character? unicode name with
    | some character => return some ((← map.find? program unicode character).getD 0)
    | none => return some 0

/-- The glyph of a code in a TrueType font (`CPDF_TrueTypeFont::LoadGlyphMap`): by names where the font is flagged for it or has one of two encodings unchanged, and else by the code. -/
def trueTypeGlyph (font : LooseFont) (program : Program) (unicode : Font.GlyphList) (toUnicode : Option CMap) (code : UInt8) : Except Stop Nat := do
  let isWinOrMac (base : Option String) : Bool := base == some "WinAnsiEncoding" || base == some "MacRomanEncoding"
  let base := base? font true true
  let hasUnicode ← [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (3, 0), (3, 1), (3, 10)].anyM fun (platform, encoding) => program.hasMap platform encoding
  let hasMacOs ← program.hasMap 1 0
  -- `DetermineEncoding`: a symbolic font has the encoding that its program has a subtable for.
  let base := if !font.isSymbolic || !isWinOrMac base then base
    else if base == some "WinAnsiEncoding" && !hasUnicode then (if hasMacOs then some "MacRomanEncoding" else none)
    else if base == some "MacRomanEncoding" && !hasMacOs then (if hasUnicode then some "WinAnsiEncoding" else none)
    else base
  if isWinOrMac base && font.changes.isEmpty || (font.flags.getD 32).testBit 5 then
    let map ← mapOf font program unicode
    -- A program with names that are no characters, and without any subtable: its glyphs are for the codes from `FirstChar` on, behind three of the system.
    if map matches .other && !program.names.get.isEmpty then return if font.first ≤ code.toNat then 3 + (code.toNat - font.first).toNat else 0
    let some name := named? font base code | return (← map.find? program unicode code.toNat).getD 0
    let character := character? unicode name
    let found ← match map, character with
      | .symbols, _ => ofSymbols? program code.toNat
      | .unicode .., some character | .names, some character => map.find? program unicode character
      | .macOs, some character => match macOsCode? unicode character with
        | some own => program.mapped? 1 0 own
        | none => glyphNamed? program name
      | _, _ => pure none
    if let some glyph := found then return glyph
    if name == ".notdef" then return (← map.find? program unicode 32).getD 0
    if let some glyph ← glyphNamed? program name then return glyph
    -- What `ToUnicode` says of the code, as the last resort.
    match ((toUnicode.bind (·.text? [code])).map String.toList) with
    | some (first :: _) => return (← map.find? program unicode first.toNat).getD 0
    | _ => return 0
  let hasAny (find? : Nat → Except Stop (Option Nat)) : Except Stop Bool := (List.range 256).anyM fun code => return (← find? code).isSome
  if ← program.hasMap 3 0 then
    if let some glyph ← ofSymbols? program code.toNat then return glyph
    if ← hasAny (ofSymbols? program) then return 0
  if hasMacOs then return (← program.mapped? 1 0 code.toNat).getD 0
  for (platform, encoding) in [(3, 10), (3, 1), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0)] do
    if ← program.hasMap platform encoding then
      if let some glyph ← program.mapped? platform encoding code.toNat then return glyph
      if ← hasAny (program.mapped? platform encoding) then return 0
  return code.toNat

/-- How far a code goes, in thousandths (`LoadCharWidths`): whole numbers, and by `LastChar` only where the array has so many. -/
def width (font : LooseFont) (program : Program) (code : UInt8) (glyph : Option Nat) : Except Stop Rat := do
  let cut (x : Rat) : Rat := (Int.tdiv x.num x.den : Int)
  let some widths := font.widths | match glyph with
    | some glyph => return cut ((← program.width? glyph).getD 0)
    | none => return 0
  let missing := (font.missingWidth.map cut).getD 0
  let last := if font.last = 0 || font.first + widths.length ≤ font.last then font.first + widths.length - 1 else font.last
  let code : Int := code.toNat
  return if 0 ≤ font.first && font.first ≤ code && code ≤ last then (((widths[(code - font.first).toNat]?).join).map cut).getD 0 else missing

/-- The name of a code in a Type 3 font. -/
def nameInType3? (font : LooseFont) (code : UInt8) : Option String := named? font (base? font false false) code

/-- How far a code of a Type 3 font goes, in text space (`CPDF_Type3Font::GetCharWidth`): `Widths` by the first number of `FontMatrix`, and what is 0 then by what `d0` or `d1` says. -/
def widthInType3 (font : LooseFont) (matrix : Raster.Transform) (ownWidth : Option Rat) (code : UInt8) : Rat :=
  let round (x : Rat) : Rat := ((x + 1 / 2).floor : Int) / 1000
  let index : Int := code.toNat - font.first
  let said := if 0 ≤ font.first && 0 ≤ index then (((font.widths.bind (·[index.toNat]?)).join).map fun width => round (1000 * width * matrix.a)).getD 0 else 0
  let scale : Rat := if matrix.a = 0 then matrix.b.abs else matrix.a.abs
  if said ≠ 0 then said else (ownWidth.map fun width => round (1000 * width * scale)).getD 0

end Chromium

/-! ## Firefox -/

namespace Firefox

def base? (font : LooseFont) : Option String :=
  font.named.filter fun name => name == "MacRomanEncoding" || name == "MacExpertEncoding" || name == "WinAnsiEncoding"

def character? (unicode : Font.GlyphList) (name : String) : Option Nat := unicode.named? name <|> spelled? name

/-- The glyph of a code in a Type 1 font (`type1FontGlyphMapping`), nothing for one that a symbolic font doesn't have in its own encoding. -/
def type1Glyph? (font : LooseFont) (program : Program) (unicode : Font.GlyphList) (code : UInt8) : Except Stop (Option Nat) := do
  let of (encoding : String) : Except Stop (Option Nat) := do match nameIn? encoding code.toNat with
    | some name => return some ((← program.named? name).getD 0)
    | none => return some 0
  if let some name := font.changed? code then
    if let some glyph ← program.named? name then return some glyph
    -- A name that is only spelled out is looked up by the first one that the list has for its character.
    let others := if (unicode.named? name).isSome then [] else ((spelled? name).map fun own => (unicode.namesOf own).take 1).getD []
    return some ((← others.findSomeM? program.named?).getD 0)
  match base? font with
  | some base => of base
  | none => if !font.isSymbolic then of "StandardEncoding" else match ← program.builtIn? code with
    | some name => program.named? name
    | none => return none

/-- The glyph of a code in a TrueType font (`readCmapTable`, `checkAndRepair`), or nothing for a code that is left out. The subtables are taken in the order that OpenType has for them. -/
def trueTypeGlyph? (font : LooseFont) (program : Program) (unicode : Font.GlyphList) (toUnicode : Option CMap) (code : UInt8) : Except Stop (Option Nat) := do
  let base := base? font
  let hasEncoding := base.isSome || !font.changes.isEmpty
  let isSymbolic := font.isSymbolic && !(base.isNone && font.isNonsymbolic && !font.changes.isEmpty)
  let some earlier ← [(1, 0), (0, 3), (0, 1), (0, 0), (99, 99)].findM? fun (platform, encoding) => if platform = 99 then pure true else program.hasMap platform encoding | return none
  let hasEarlier := earlier.1 ≠ 99
  let (platform, encoding) ← do
    if isSymbolic && (← program.hasMap 3 0) then pure (3, 0)
    else if (hasEncoding || !hasEarlier) && (← program.hasMap 3 1) then pure (3, 1)
    else pure earlier
  let base := base.filter (· != "MacExpertEncoding")
  let inBase? := base.bind (nameIn? · code.toNat)
  let byName := hasEncoding && !isSymbolic && ((platform, encoding) == (3, 1) || (platform, encoding) == (1, 0))
  let mapped ← do
    if byName then match font.changed? code <|> inBase? <|> Font.nameIn? "StandardEncoding" code.toNat with
      | none => pure none
      | some name => match platform, character? unicode name with
        | 3, some character => program.mapped? 3 1 character
        | 3, none => match (toUnicode.bind (·.text? [code])).map String.toList with
          | some (first :: _) => program.mapped? 3 1 first.toNat
          | _ => pure none
        | _, character =>
          let names := name :: (if (unicode.named? name).isSome then [] else (character.map fun own => (unicode.namesOf own).take 1).getD [])
          match (List.range 256).find? fun own => (nameIn? "MacRomanEncoding" own).any names.contains with
          | some own => program.mapped? 1 0 own
          | none => pure none
    else if (platform, encoding) == (3, 0) then
      match ← program.mapped? 3 0 (0xF000 + code.toNat) with
      | some glyph => pure (some glyph)
      | none => program.mapped? 3 0 code.toNat
    else if platform = 99 then pure none
    else program.mapped? platform encoding code.toNat
  let post ← if base.isNone && font.changes.isEmpty then pure none else match font.changed? code <|> inBase? with
    | some name => program.postNamed? name
    | none => pure none
  let post := post.filter (· ≠ 0)
  return (if platform = 0 then post <|> mapped else mapped <|> post) <|> (if code = 0 then some 0 else none)

/-- How far a code goes, in thousandths (`extractWidths`): `Widths` from `FirstChar` on, whatever `LastChar` says. A font without that array has the widths of a standard font. -/
def width (font : LooseFont) (isTrueType : Bool) (unicode : Font.GlyphList) (code : UInt8) : Rat :=
  let index : Int := code.toNat - font.first
  match font.widths with
  | some widths => ((if 0 ≤ index then widths[index.toNat]? else none).join).getD (font.missingWidth.getD 0)
  | none => if font.baseFont.isEmpty then 0 else
    let encoding := (base? font).getD (if font.isSymbolic then "MacRomanEncoding" else if isTrueType && !font.isNonsymbolic then "WinAnsiEncoding" else "StandardEncoding")
    let of (name : Option String) : Option Rat := (unicode.widthIn? font.baseFont (name.getD "")).map (↑·)
    (of (font.changed? code) <|> of (nameIn? encoding code.toNat)).getD 0

/-- The name of a code in a Type 3 font. -/
def nameInType3? (font : LooseFont) (code : UInt8) : Option String :=
  font.changed? code <|> nameIn? ((base? font).getD (if font.isSymbolic then "MacRomanEncoding" else "StandardEncoding")) code.toNat

def widthInType3 (font : LooseFont) (matrix : Raster.Transform) (unicode : Font.GlyphList) (code : UInt8) : Rat := width font false unicode code * matrix.a

end Firefox

end LooseFont

/-- What is taken of two viewers and of the text (spec 070 DEC-12): each viewer's profile has what its viewer does, and the standards profile what both do, or else what the text says, which can be
that it refuses the file. Without a profile, for a device that is no screen, the text says it alone. -/
def byViewers {α : Type} [BEq α] (viewer : Option Profile) (chromium firefox : Except Stop α) (text : Except Stop α) : Except Stop α := match viewer with
  | none => text
  | some .chromium => chromium
  | some .firefox => firefox
  | some .standard => match chromium, firefox with
    | .ok one, .ok other => if one == other then .ok one else text
    | _, _ => text

/-- spec 070 FR4: where both viewers do the same, every profile does on a screen. -/
theorem byViewers_of_both {α : Type} [BEq α] [LawfulBEq α] (profile : Profile) (both : α) (text : Except Stop α) : byViewers (some profile) (.ok both) (.ok both) text = .ok both := by
  cases profile <;> simp [byViewers]

end Pdf
