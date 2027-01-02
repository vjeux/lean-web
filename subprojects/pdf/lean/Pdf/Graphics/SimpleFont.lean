import Pdf.Filter.Decode
import Pdf.Graphics.FontInViewers
import Pdf.Reader

/-!
# Fonts whose codes are single bytes (ISO 32000-2, 9.6)

What a code shows is asked in two steps (9.6.5.1, 0x46f5c336): which glyph it is, by the font's encoding and its program, and how far it moves the text, by `Widths`. Written from the sentences of
9.6.4, 9.6.5.1 to 9.6.5.4 and of tables 109, 110, 112 and 113, each named by its number.
-/

namespace Pdf

open Raster (Transform)

/-! ## The `Encoding` entry (9.6.5.1) -/

/-- What an `Encoding` entry says (9.6.5.1: 0x21d46385, 0xa9f77508; table 109, 0x3c472cdc). -/
inductive NamedEncoding where
  /-- The name of a predefined encoding. -/
  | named (name : String)
  /-- An encoding dictionary: its `BaseEncoding`, if it has one (table 112, 0x9f489182), and what its `Differences` change. -/
  | differences (base : Option String) (changes : List (Nat × String))
deriving Repr, Inhabited

namespace NamedEncoding

/-- The three encodings that a file can name (9.6.5.1: 0xa0e9a929, 0x24d357c1, 0x21d46385; table 112, 0x9f489182). `StandardEncoding` is none of them: as a name it says nothing (0xbf591284). -/
def predefined : List String := ["MacRomanEncoding", "MacExpertEncoding", "WinAnsiEncoding"]

/-- The codes and names of a `Differences` array (9.6.5.1, 0xbc663ea5; table 112: 0xdfa61200, 0x88de077e): a number is the first of the codes that are changed (0xa5f2f25e), the name behind it
belongs to that code (0x1d2ecb28), and each name after it to the next code, until another number comes or the array ends (0x581f9e38). Something else in it, or a name before the first number, is
against the text. -/
def changesOf (place : Place) (items : List Object) : Except Stop (List (Nat × String)) :=
  go items none []
where
  go : List Object → Option Nat → List (Nat × String) → Except Stop (List (Nat × String))
    | [], _, done => .ok done.reverse
    | item :: rest, next, done => match place.follow item, next with
      | .integer code, _ => match Object.natural? (.integer code) with
        | some code => go rest (some code) done
        | none => .error Font.wrong
      | .name name, some code => go rest (some (code + 1)) ((code, name) :: done)
      | _, _ => .error Font.wrong

/-- Read an `Encoding` entry. A name that is none of the three, and a `BaseEncoding` that is none of them, are against the text (9.6.5.1, 0x21d46385; table 112, 0x9f489182). -/
def read (place : Place) (object : Object) : Except Stop NamedEncoding := do
  match place.follow object with
  | .name name => if predefined.contains name then return .named name else throw Font.wrong
  | .dictionary entries =>
    let get := Gen.Encoding.get place entries
    let base ← match get Gen.Encoding.BaseEncoding with
      | none => pure none
      | some (.name name) => if predefined.contains name then pure (some name) else throw Font.wrong
      | some _ => throw Font.wrong
    let changes ← match get Gen.Encoding.Differences with
      | none => pure []
      | some (.array items) => changesOf place items
      | some _ => throw Font.wrong
    return .differences base changes
  | _ => throw Font.wrong

/-- The name that `Differences` has for a code. The sequences do not overlap (9.6.5.1, 0xdadcc80c); where a file breaks that, the last one holds. -/
def changed? : NamedEncoding → Nat → Option String
  | .named _, _ => none
  | .differences _ changes, code => (changes.reverse.find? (·.1 == code)).map (·.2)

end NamedEncoding

/-! ## Widths (tables 109 and 110) -/

/-- `FirstChar`, `LastChar` and `Widths` (table 109: 0x1bd461ad, 0xffd98b44, 0x24932da6; table 110 has the same). Each can be missing in a file before 2.0 for a standard font (9.6.2.2, 0xa2784ef3). -/
structure Widths where
  first : Int
  last : Int
  values : List Rat
deriving Repr, Inhabited

/-- The element of `Widths` for a code: the one whose place is the code less `FirstChar` (0x24932da6), and nothing outside of `FirstChar` to `LastChar` (0xb4f1c341, 0xe9b43919). -/
def Widths.of? (widths : Widths) (code : UInt8) : Option Rat :=
  let code : Int := code.toNat
  if widths.first ≤ code && code ≤ widths.last then widths.values[(code - widths.first).toNat]? else none

/-- The three entries, or nothing where one is missing. An array of other things than numbers, or of fewer than the codes from `FirstChar` to `LastChar`, is against the text (0x24932da6). -/
def Widths.read? (place : Place) (first last values : Option Object) : Except Stop (Option Widths) := do
  let some first := first | return none
  let some last := last | return none
  let some values := values | return none
  let .integer first := place.follow first | throw Font.wrong
  let .integer last := place.follow last | throw Font.wrong
  let some values := Function.numbers? place values | throw Font.wrong
  if (values.length : Int) < last - first + 1 then throw Font.wrong
  return some { first, last, values }

/-! ## Type 1 and TrueType (9.6.2, 9.6.3, 9.6.5.2, 9.6.5.4) -/

/-- A Type 1 or TrueType font. -/
structure SimpleFont where
  name : String
  descriptor : Descriptor
  file : Option ProgramFile
  kind : SimpleKind := .type1
  /-- Whether `Subtype` is one of the three that the text has. -/
  isKnown : Bool := true
  /-- 9.6.5.1, 0x3f7d3147; table 109, 0x155aabd3. -/
  encoding : Option NamedEncoding := none
  widths : Option Widths := none
  toUnicode : Option CMap := none
  /-- Who shows it on a screen, or nothing for another device, and its dictionary as the viewers of browsers read it. -/
  viewer : Option Profile := none
  loose : LooseFont := {}
  /-- What is against the text in the dictionary, if something is. -/
  refused : Option Stop := none
deriving Inhabited

namespace SimpleFont

/-- From the font's dictionary, whose `Subtype` is `Type1`, `MMType1` or `TrueType`, with what its `FontDescriptor` and its `ToUnicode` are. A TrueType font has the same entries (9.6.3, 0xb9a7bc8e).

Another `Subtype` is against the text (9.5), and both viewers show such a font as what its program is then (`docs/spec-issues/pdf-fonts-against-the-text.md`). -/
def read (place : Place) (viewer : Option Profile) (subtype : String) (entries : Dictionary) (descriptor : Descriptor) (file : Option ProgramFile) (toUnicode : Option CMap) :
    Except Stop SimpleFont :=
  let get := Gen.Type1Font.get place entries
  let isKnown := subtype == "TrueType" || subtype == "Type1" || subtype == "MMType1"
  let own : SimpleFont := {
    -- Table 109, 0x1693274c
    name := match get Gen.Type1Font.BaseFont with | some (.name name) => name | _ => descriptor.name
    descriptor, file, toUnicode, viewer, isKnown
    kind := if subtype == "TrueType" || !isKnown && file matches some (.trueType _) then .trueType else .type1
    loose := LooseFont.read place entries }
  let byText : Except Stop SimpleFont := do
    if !isKnown then throw Font.wrong
    let widths ← Widths.read? place (get Gen.Type1Font.FirstChar) (get Gen.Type1Font.LastChar) (get Gen.Type1Font.Widths)
    -- 9.2.4, 0xf66eb1d1: only the standard fonts, which are in no file, can lack them (9.6.2.2, 0xa2784ef3).
    if widths.isNone && file.isSome then throw Font.wrong
    return { own with encoding := ← (get Gen.Type1Font.Encoding).mapM (NamedEncoding.read place), widths }
  match byText, viewer with
  | .error stop, some _ => .ok { own with refused := some stop }
  | byText, _ => byText

/-- The name of a code in a Type 1 font: the one that `Encoding` has takes the place of the program's (9.6.5.2, 0x55f089ac; 9.6.5.1, 0x3f7d3147; table 109, 0x155aabd3), and without that entry the
program's own encoding holds (0x23a5325d).

What `Differences` don't change is the base encoding's. Without `BaseEncoding` it is that of a font program in the file (table 112: 0x2d5067cb, 0x32715230), and for one that is not in it
`StandardEncoding`, unless the font is symbolic, whose own encoding holds then as well (0x1e8a5cae; 9.8.2, 0x44ad8a22). Two of the standard fonts are (D.1: 0x80faeac9, 0x64402fa9), and as these can lack their
descriptor (9.6.2.2, 0xa2784ef3) only their name says it then. -/
def nameOf? (font : SimpleFont) (program : Program) (code : UInt8) : Except Stop (Option String) := do
  match font.encoding with
  | none => program.builtIn? code
  | some (.named name) => return Font.nameIn? name code.toNat
  | some own@(.differences base _) => match own.changed? code.toNat, base with
    | some name, _ => return some name
    | none, some base => return Font.nameIn? base code.toNat
    | none, none =>
      if font.file.isSome || font.descriptor.isSymbolic || font.name == "Symbol" || font.name == "ZapfDingbats" then program.builtIn? code
      else return Font.nameIn? "StandardEncoding" code.toNat

/-- The glyph of a code in a Type 1 font: the one with its name (9.6.5.2, 0x61316f7e; 0x97141266), and `.notdef` for a name that the program has no glyph for (0x2d62f5b5; 0xbe9803cf). A code
without any name has that glyph, too. -/
def type1Glyph? (font : SimpleFont) (program : Program) (code : UInt8) : Except Stop (Option Nat) := do
  let own ← match ← font.nameOf? program code with
    | some name => program.named? name
    | none => pure none
  match own with
  | some glyph => return some glyph
  | none => program.named? ".notdef"

/-- Whether the codes of a TrueType font go by the names of characters: with `MacRomanEncoding` or `WinAnsiEncoding` as the `Encoding` entry, or with the flag `Nonsymbolic` (9.6.5.4, 0x8747d5d5). The
entry is as if it weren't there where the flag `Symbolic` is set (0x371eea64). Of the two flags that one is asked (9.8.2, 0x17224cf9), so this is so for every font without it. -/
def goesByNames (font : SimpleFont) : Bool := !font.descriptor.isSymbolic

/-- The table from codes to names of a TrueType font (9.6.5.4): `MacRomanEncoding` or `WinAnsiEncoding` as it is (0x0bba04e5), or the dictionary's `BaseEncoding` (0xbb5e9490), changed by `Differences`
(0x8157c4e5), and for each code that has no name yet `StandardEncoding`'s (0x39e95d83). `MacExpertEncoding` by its name alone is in none of these sentences. -/
def tableName? (font : SimpleFont) (code : UInt8) : Option String :=
  let own := match font.encoding with
    | some (.named name) => if name == "MacExpertEncoding" then none else Font.nameIn? name code.toNat
    | some own@(.differences base _) => own.changed? code.toNat <|> base.bind (Font.nameIn? · code.toNat)
    | none => none
  own <|> Font.nameIn? "StandardEncoding" code.toNat

/-- The codes of a name in the standard Roman encoding of Mac OS: `MacRomanEncoding` with the entries of table 113, by which the Euro has the currency sign's place (9.6.5.4: 0x5af8e351, 0xcf038772). A
name can have two codes there, such as the space (D.2, 0x697d1367). -/
def macOsCodes (name : String) : List Nat :=
  let additions := Gen.macOsRomanAdditions
  let own := (additions.filter (·.name == name)).map (·.code)
  let roman := (Gen.latinCharacters.filter (·.name == name)).filterMap (·.macRoman) ++ (if name == "space" then [0o312] else [])
  own ++ roman.filter fun code => !additions.any (·.code == code)

/-- The glyph of a name in a TrueType program (9.6.5.4, 0xed9a0614): with a subtable (3, 1) by the character that the Adobe Glyph List has for the name (0xf8285de3, 0x8423aeb1, 0xed0d6834,
0x044e498e), and without that one with a subtable (1, 0) by its code in Mac OS's Roman encoding (0x4b42fee8, 0xcf038772, 0x148ada77). A name that leads to no glyph so is looked up in `post`
(0xa6aacf68, 0xf72a0c55). -/
def glyphOfName? (program : Program) (unicode : Font.GlyphList) (name : String) : Except Stop (Option Nat) := do
  let mapped ←
    if ← program.hasMap 3 1 then match unicode.named? name with
      | some character => program.mapped? 3 1 character
      | none => pure none
    else if ← program.hasMap 1 0 then (macOsCodes name).findSomeM? (program.mapped? 1 0 ·)
    else pure none
  match mapped with
  | some glyph => return some glyph
  | none => program.postNamed? name

/-- The glyph of a code in a TrueType program that is asked without names (9.6.5.4, 0x371eea64): in a subtable (3, 0) as it is, or with F0, F1 or F2 in front, whichever the range of its codes has
(0xf7e31547, 0x222fbf13), and without that subtable in (1, 0) as it is (0x7c802147). -/
def glyphOfByte? (program : Program) (code : UInt8) : Except Stop (Option Nat) := do
  let ranges := [0x0000, 0xF000, 0xF100, 0xF200]
  if ← program.hasMap 3 0 then
    let used ← ranges.filterM fun high => (List.range 256).anyM fun code => return (← program.mapped? 3 0 (high + code)).isSome
    -- All codes are in one of the ranges, and where a program breaks that, the text says nothing of the glyph.
    if 1 < used.length then throw Font.wrong
    ranges.findSomeM? fun high => program.mapped? 3 0 (high + code.toNat)
  else if ← program.hasMap 1 0 then program.mapped? 1 0 code.toNat
  else return none

/-- The glyph of a code in a TrueType font: by the names of characters (`goesByNames`), and without names for a font that is symbolic or has no `Encoding` entry (9.6.5.4, 0x371eea64). A font that is
not symbolic and has no such entry is in both of these sentences: what no name leads to is asked without names, too. One that no way leads to shows what stands for a character that is missing: the
text leaves that to who reads it (0xfed526d2), and glyph 0 is what the format has for it. -/
def trueTypeGlyph? (font : SimpleFont) (program : Program) (unicode : Font.GlyphList) (code : UInt8) : Except Stop (Option Nat) := do
  let byName ← match if font.goesByNames then font.tableName? code else none with
    | some name => glyphOfName? program unicode name
    | none => pure none
  match byName with
  | some glyph => return some glyph
  | none => if font.descriptor.isSymbolic || font.encoding.isNone then return some ((← glyphOfByte? program code).getD 0) else return some 0

/-- How far a code moves the text, in text space of size 1, where 1000 is 1 (table 109, 0x63edeb94): its element of `Widths` (0x24932da6), and outside of these the descriptor's `MissingWidth`
(0xb4f1c341; table 120, 0x5d52f582). They are to be those of the program (0xa8d2ee86), which is a rule for files: where they aren't, `Widths` counts, as in both viewers (spec 070 DEC-12). Only a font without the three entries, which the
standard 14 may be before 2.0, has the widths of its program (9.6.2.2: 0xa2784ef3, 0x1d42e9a0). -/
def advance (font : SimpleFont) (program : Program) (code : UInt8) (glyph : Option Nat) : Except Stop Rat := do
  match font.widths with
  | some widths => return (widths.of? code).getD font.descriptor.missingWidth / 1000
  | none => match glyph with
    | some glyph => return ((← program.width? glyph).getD font.descriptor.missingWidth) / 1000
    | none => return font.descriptor.missingWidth / 1000

/-- What the text says of something in the font, or what it refuses the font for, or its program. -/
def byText {α : Type} (font : SimpleFont) (program : Program) (own : Except Stop α) : Except Stop α := match font.refused <|> program.refused with
  | some stop => .error stop
  | none => own

/-- The glyph of a code: by the text, and by what the viewers of browsers do (`byViewers`; `docs/spec-issues/pdf-fonts-against-the-text.md`). Chromium's viewer goes by `Subtype`, and Firefox's by what
the program is. -/
def glyph? (font : SimpleFont) (program : Program) (unicode : Font.GlyphList) (code : UInt8) : Except Stop (Option Nat) :=
  byViewers font.viewer
    (if font.isKnown && font.kind = .trueType then some <$> LooseFont.Chromium.trueTypeGlyph font.loose program unicode font.toUnicode code
      else LooseFont.Chromium.type1Glyph? font.loose program unicode code)
    (if program.isTrueType then LooseFont.Firefox.trueTypeGlyph? font.loose program unicode font.toUnicode code else LooseFont.Firefox.type1Glyph? font.loose program unicode code)
    (font.byText program (match font.kind with | .type1 => font.type1Glyph? program code | .trueType => font.trueTypeGlyph? program unicode code))

/-- What a code shows. A font that is not in the file is shown with another one, whose glyphs are chosen by the text. -/
def shown (font : SimpleFont) (program : Program) (unicode : Font.GlyphList) (code : UInt8) : Except Stop Font.Shown := do
  let name ← match font.kind with
    | .type1 => font.nameOf? program code
    | .trueType => pure (if font.goesByNames then font.tableName? code else none)
  let text := Font.textOf? font.toUnicode unicode [code] name
  if font.file.isNone then
    let glyph ← font.byText program (match font.kind with | .type1 => font.type1Glyph? program code | .trueType => font.trueTypeGlyph? program unicode code)
    return { code := [code], glyph := glyph.map .inl, advance := ← font.advance program code glyph, isSpace := code == 32, text }
  let glyph ← font.glyph? program unicode code
  let advance ← byViewers font.viewer (return (← LooseFont.Chromium.width font.loose program code glyph) / 1000)
    (.ok (LooseFont.Firefox.width font.loose (font.isKnown && font.kind = .trueType) unicode code / 1000)) (font.byText program (font.advance program code glyph))
  return { code := [code], glyph := glyph.map .inl, advance, isSpace := code == 32, text }

end SimpleFont

/-! ## Type 3 (9.6.4, 9.6.5.3) -/

/-- A Type 3 font: its glyphs are content streams in its own dictionary (9.6.4: 0x0ec38d3a, 0x137e5311). -/
structure Type3Font where
  /-- `FontMatrix`, from glyph space to text space (table 110, 0x96bb9e9e; 9.2.4, 0xb05e23b7). -/
  matrix : Transform
  /-- What its glyphs use by name (table 110, 0x1033599b). -/
  resources : Option Dictionary
  /-- `CharProcs`: the glyphs by their names (9.6.4, 0xe03d41be; 9.6.5.3, 0xb76340d0; table 110, 0xa118e945). -/
  glyphs : Dictionary := []
  /-- The names of the codes (9.6.4, 0x323fd8b6), of which its `Encoding` alone says something (9.6.5.3, 0xf52c0294; table 110, 0x9163b209). -/
  encoding : NamedEncoding := .differences none []
  widths : Option Widths := none
  toUnicode : Option CMap := none
  /-- As in `SimpleFont`. -/
  viewer : Option Profile := none
  loose : LooseFont := {}
  refused : Option Stop := none
  /-- How wide a glyph says itself that it is, in `d0` or `d1`. -/
  ownWidth? : Object → Option Rat := fun _ => none
deriving Inhabited

namespace Type3Font

/-- The width with which the description of a glyph begins (table 111). -/
def widthOf? (place : Place) (limits : Limits) (stream : Object) : Option Rat := match place.follow stream with
  | .stream entries data => match do objectsAt (← decoded place entries data limits) 0 false limits.depth with
    | .ok ((operands, .word operator), _) => if operator == "d0" || operator == "d1" then operands.head?.bind Object.number? else none
    | _ => none
  | _ => none

/-- From the font's dictionary, whose `Subtype` is `Type3`, with what its `ToUnicode` is. Its matrix, its glyphs, its encoding and its widths are all required (table 110). The viewers of browsers
read one that lacks some of these, and without a matrix each has another one. -/
def read (place : Place) (viewer : Option Profile) (entries : Dictionary) (toUnicode : Option CMap) (limits : Limits) : Except Stop Type3Font := do
  let get := Gen.Type3Font.get place entries
  let matrix ← match (get Gen.Type3Font.FontMatrix).bind place.matrix?, viewer with
    | some matrix, _ => pure matrix
    | none, some .chromium => pure {}
    | none, some .firefox => pure ⟨1 / 1000, 0, 0, 1 / 1000, 0, 0⟩
    | none, _ => throw Font.wrong
  let glyphs := match get Gen.Type3Font.CharProcs with | some (.dictionary glyphs) => some glyphs | _ => none
  let own : Type3Font := {
    matrix, toUnicode, viewer
    loose := LooseFont.read place entries
    ownWidth? := widthOf? place limits
    -- 7.3.7: a key whose value is null is not there.
    glyphs := (glyphs.getD []).filter fun (_, stream) => !(place.follow stream matches .null)
    resources := match get Gen.Type3Font.Resources with | some (.dictionary own) => some own | _ => none }
  let byText : Except Stop Type3Font := do
    if glyphs.isNone then throw Font.wrong
    let some encoding := get Gen.Type3Font.Encoding | throw Font.wrong
    let some widths ← Widths.read? place (get Gen.Type3Font.FirstChar) (get Gen.Type3Font.LastChar) (get Gen.Type3Font.Widths) | throw Font.wrong
    return { own with encoding := ← NamedEncoding.read place encoding, widths := some widths }
  match byText, viewer with
  | .error stop, some _ => return { own with refused := some stop }
  | byText, _ => byText

/-- The name of a code: the one in `Differences` (9.6.4, 0xc3d96a96; table 110, 0x9163b209), or that of a `BaseEncoding` where the dictionary has one (table 112, 0x9f489182). There is no name for
all others (9.6.5.3). -/
def nameOf? (font : Type3Font) (code : UInt8) : Option String := match font.encoding with
  | .named name => Font.nameIn? name code.toNat
  | .differences base _ => font.encoding.changed? code.toNat <|> base.bind (Font.nameIn? · code.toNat)

/-- How far a code moves the text: its element of `Widths`, and 0 outside of these (table 110, 0xe9b43919), led from glyph space to text space by `FontMatrix` (0x65d5b871). Of a width that the matrix
turns only the part along the line counts (0xff9a89fd, 0x872d5020). -/
def advance (font : Type3Font) (code : UInt8) : Rat := ((font.widths.bind (·.of? code)).getD 0) * font.matrix.a

/-- What a code shows: the stream of its name in `CharProcs` (9.6.4: 0x04f0aad4, 0x5549c038), and no glyph where the name is not there (0x15d551f3). Both viewers have names for codes that the font's
`Encoding` says nothing of, and go by `Widths` without `LastChar` (`docs/spec-issues/pdf-fonts-against-the-text.md`). -/
def shown (font : Type3Font) (unicode : Font.GlyphList) (code : UInt8) : Except Stop Font.Shown := do
  let name := font.nameOf? code
  let byText {α : Type} (own : α) : Except Stop α := match font.refused with | some stop => .error stop | none => .ok own
  -- Names without a stream are as good as none.
  let there (name : Option String) : Option String := name.filter fun name => (font.glyphs.lookup name).isSome
  let inChromium := there (LooseFont.Chromium.nameInType3? font.loose code)
  let inFirefox := there (LooseFont.Firefox.nameInType3? font.loose code)
  let drawn ← byViewers font.viewer (.ok inChromium) (.ok inFirefox) (byText (there name))
  let glyph := drawn.bind fun name => font.glyphs.lookup name
  let advance ← byViewers font.viewer (.ok (LooseFont.Chromium.widthInType3 font.loose font.matrix (glyph.bind font.ownWidth?) code))
    (.ok (LooseFont.Firefox.widthInType3 font.loose font.matrix unicode code)) (byText (font.advance code))
  return { code := [code], glyph := glyph.map .inr, advance, isSpace := code == 32, text := Font.textOf? font.toUnicode unicode [code] name }

end Type3Font

end Pdf
