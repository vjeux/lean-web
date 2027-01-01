import Pdf.Graphics.CMap
import Pdf.Gen.Constants
import Raster.Curve
import Pdf.Graphics.Geometry

/-!
# Fonts (ISO 32000-2, 9.5 to 9.10)

A font is a dictionary that says how the bytes of a string choose glyphs and how far each of them moves the place for the next (0x4e73605e,
0xf4f586ea; 9.2.1: 0x56f36abe; 9.2.2, 0xda877d48). The shapes are in a font program (9.1, 0x0dfd70c8; 9.2.1: 0x3ba55694, 0x539c5b73), which
another library reads: here it is a `Program`. The glyphs of a font of type 3 are content streams.
-/

namespace Pdf

open Raster (Point Transform)

/-- What a font program has, asked by whatever the text chooses glyphs with: something, nothing, or a stop where the part of the program
that would say it can't be read. Shapes are in glyph space, and `matrix` leads from there to text space (9.2.4, 0x5630b4b4; 8.3.2.4:
0x4282559a, 0x348a74d4). They are for showing and printing the document and for nothing else (9.9.1, 0x8fb7d0c0; 8.3.2.4, 0x416228fc). -/
structure Program where
  /-- The glyph with a name, for Type 1 and CFF (9.6.5.2). -/
  named? : String → Except Stop (Option Nat) := fun _ => .ok none
  /-- The name for a code in the encoding of the program itself (9.6.5.1, 0x19325f4c; 9.6.5.2, 0x23a5325d). -/
  builtIn? : UInt8 → Except Stop (Option String) := fun _ => .ok none
  /-- The glyph for a code in a subtable of `cmap`, by its platform and its encoding (9.6.5.4: 0x3af81395). Only a simple font needs one
  (9.9.1: 0xff186710, 0x0092ae5c). -/
  mapped? : (platform encoding code : Nat) → Except Stop (Option Nat) := fun _ _ _ => .ok none
  /-- Whether the program has such a subtable. -/
  hasMap : (platform encoding : Nat) → Except Stop Bool := fun _ _ => .ok false
  /-- The glyph with a name in `post` (9.6.5.4: 0xe669c871, 0xf72a0c55). -/
  postNamed? : String → Except Stop (Option Nat) := fun _ => .ok none
  /-- The glyph of a character of a collection, where the program is one with such characters (9.7.4.2, 0x37b6aa39). -/
  ofCid? : Nat → Option Nat := fun _ => none
  hasCids : Bool := false
  glyphs : Nat
  /-- The outline of a glyph as a path, filled by the rule of the winding number. Whether the program itself says something else makes no
  difference (9.9.1: 0xa1d6502a, 0x76de10e2). -/
  outline? : Nat → Except Stop (Option Raster.Path) := fun _ => .ok none
  /-- How far a glyph moves, in glyph space. -/
  width? : Nat → Except Stop (Option Rat) := fun _ => .ok none
  /-- How high and how low its letters go, as a descriptor has it (table 120), for a standard font that has none (9.6.2.2). -/
  ascent : Rat := 0
  descent : Rat := 0
  matrix : Transform

/-- What is known of a font without its program (9.8.1: 0x1a65f989, 0xeecb7a6e; table 120: 0x103e5174, 0xe96aed04, 0xf1c218d0, 0x078fed27,
0x18d797a4, 0xd3f9ffec, 0xa5c4960e, 0xf99fb0ac, 0x8c17a1b3, 0xe305bdf0). It is for whoever has to look for another font. The language of a
font is a tag of BCP 47 (table 122, 0x77e444f8). A box of zeros says nothing (table 110: 0x73cb29db, 0x1c5a01ab). What it says is for all
glyphs, unless a class of them has something else (9.8.3.3, 0xaa00a19a). -/
structure Descriptor where
  name : String := ""
  /-- 9.8.2: 0xb6c98f0d, 0x8d98aace. -/
  flags : Nat := 0
  box : Option Rectangle := none
  italicAngle : Rat := 0
  weight : Option Rat := none
  missingWidth : Rat := 0
  /-- How high and how low its letters go, and how far lines are from each other, for whoever sets a text in it (table 120: 0xeb82a03b,
  0x1eda3977, 0x68eb0629). -/
  ascent : Rat := 0
  descent : Rat := 0
  leading : Rat := 0
  /-- The family that it belongs to, and how wide it is among its kind, such as `Condensed` (table 120: 0x3dfd6234, 0x3107f6ac). -/
  family : Option String := none
  stretch : Option String := none
  /-- How high its capital letters are, and its small ones without a stem such as an x (table 120: 0xcbd4209c, 0x85358ed6). -/
  capHeight : Rat := 0
  xHeight : Rat := 0
  /-- How thick its upright stems are and those that lie, or nothing where the file says 0 (table 120: 0x43ceeb77, 0xd0a480be,
  0x813631b4). -/
  stemV : Option Rat := none
  stemH : Option Rat := none
  /-- How wide its glyphs are, on average and at most (table 120: 0xb34dae31, 0xab12c12d). -/
  averageWidth : Rat := 0
  greatestWidth : Rat := 0
deriving Repr, Inhabited

/-- Whether a flag is set, by its place in table 121. -/
def Descriptor.has (descriptor : Descriptor) (place : Nat) : Bool := descriptor.flags.testBit (place - 1)

/-- What the flags say of a font, each by its name in table 121 (Figure 63). -/
def Descriptor.characteristics (descriptor : Descriptor) : List String := Gen.fontFlags.filterMap fun flag =>
  if descriptor.has flag.bits.1 then flag.name else none

/-- Whether some glyphs are not of the Latin set (9.8.2: 0x16e6cc6b, 0x17224cf9, 0x8ce8474b; table 121: 0xa5186d6f, 0x8f5b82a6; 9.6.5.1,
0x95fb8269). The other flag is its opposite, and where neither or both are set this one counts. -/
def Descriptor.isSymbolic (descriptor : Descriptor) : Bool := descriptor.has 3

/-- The program in a file, by the entry that has it (table 124: 0x9f77856e, 0xde3234b9; table 120, 0xae508fcb). Which of these a CIDFont can
have is in 9.7.4.2 (0xe29b7d0c). -/
inductive ProgramFile where
  /-- `FontFile`: a Type 1 font (table 124, 0x0f96a4fe), with the lengths of its three parts (tables 125: 0x9ea2b411, 0x392f03dd,
  0x0a9db65f, 0x04c53ee5). -/
  | type1 (data : ByteArray) (clear encrypted fixed : Nat)
  /-- `FontFile2` (0xcc3bd194, 0x9dc48bbb, 0x774e4033; 9.9.1, 0xe12f327e). -/
  | trueType (data : ByteArray)
  /-- `FontFile3` with a subtype: `Type1C`, `CIDFontType0C` or `OpenType` (0xd77f1c6a, 0x0ece2594, 0x3375b7d9, 0x8b08feb1, 0x992edd27;
  9.9.1, 0x77b1c094). -/
  | other (subtype : String) (data : ByteArray)
deriving Inhabited

/-- How each byte of a simple font chooses a glyph. -/
inductive SimpleKind where
  /-- `Type1` and `MMType1` (9.6.2; 9.6.2.3: 0xb9f5d21b, 0x7308e22a, 0x3293f5ec). -/
  | type1
  /-- `TrueType` (9.6.3: 0x71383b1b, 0x7b4a6e1b). -/
  | trueType
deriving Repr, DecidableEq

/-- An encoding: the name that a code has, if it was changed or taken from a table, and whether the font has `Encoding` at all. -/
structure Encoding where
  /-- One of the encodings with a name (table 112, 0x9f489182), where it is not that of the program. -/
  base : Option String := none
  differences : List (Nat × String) := []
  isGiven : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- The metrics of a character in a CIDFont, in thousandths of text space (9.7.4.3). Only `W2` and `DW2` have them, never the font program
(9.9.1: 0x2e8326d4, 0x8636b764). -/
structure VerticalMetrics where
  /-- How far down the next glyph is, and from where on the horizontal origin the glyph hangs. -/
  advance : Rat
  x : Rat
  y : Rat
deriving Repr, DecidableEq, Inhabited

inductive Font where
  | simple (kind : SimpleKind) (name : String) (descriptor : Descriptor) (file : Option ProgramFile) (encoding : Encoding) (firstChar : Nat)
      (widths : List Rat)
      (hasWidths : Bool) (toUnicode : Option CMap)
  /-- Type 3 (9.6.4: 0x137e5311, 0xe03d41be, 0x323fd8b6; table 110: 0xa118e945, 0x9163b209): glyphs that are content streams. -/
  | type3 (matrix : Transform) (glyphs : Dictionary) (encoding : List (Nat × String)) (firstChar : Nat) (widths : List Rat)
      (resources : Option Dictionary)
      (toUnicode : Option CMap)
  /-- Type 0 (9.7.1: 0x6b1ce8b1, 0xbf846a4a; 9.7.2: 0xcbfe8ba4, 0x32724bbd, 0xf7fce529): a CMap and one font with characters by numbers. -/
  | composite (map : CMap) (name : String) (descriptor : Descriptor) (file : Option ProgramFile) (isTrueType : Bool)
      (toGlyph : Option ByteArray) (defaultWidth : Rat)
      (widths : List (Nat × Nat × List Rat)) (vertical : Rat × Rat) (verticals : List (Nat × Nat × List VerticalMetrics))
          (collection : String × String) (toUnicode : Option CMap)
deriving Inhabited

namespace Font

def wrong : Stop := .wrong ⟨0, .font⟩

/-! ## Encodings (9.6.5) -/

/-- The name for a code in an encoding with a name (9.6.5.1: 0xa0e9a929, 0xbf591284; Annex D). D.1, 0x02f9d596; table D.1: 0x0bbad8cf,
0x6fc9b5b0, 0xa43efec0. The standard one has no name that a file could say (0x585bef5a). -/
def nameIn? (encoding : String) (code : Nat) : Option String :=
  let latin (codeOf : LatinCharacter → Option Nat) := (Gen.latinCharacters.find? fun one => codeOf one == some code).map (·.name)
  match encoding with
  | "StandardEncoding" => latin (·.standard)
  -- D.2, 0x697d1367: a space at 312 (octal), too.
  | "MacRomanEncoding" => latin (·.macRoman) <|> (if code = 0o312 then some "space" else none)
  -- D.2: every code of `WinAnsiEncoding` from 41 (octal) on that nothing has is a bullet, 255 is a hyphen and 240 a space.
  | "WinAnsiEncoding" => latin (·.winAnsi) <|> (if code = 0o240 then some "space" else if code = 0o255 then some "hyphen"
    else if 0o40 < code then some "bullet" else none)
  | "MacExpertEncoding" => (Gen.expertCharacters.find? (·.code == code)).map (·.name)
  | _ => none

/-- `Differences` (9.6.5.1: 0xbc663ea5, 0xa5f2f25e, 0xdadcc80c): a code, and then names for it and those behind it. -/
def differences (place : Place) : (items : List Object) → (code : Nat) → Except Stop (List (Nat × String))
  | [], _ => .ok []
  | item :: rest, code => match place.follow item with
    | .integer code => if 0 ≤ code && code < 256 then differences place rest code.toNat else .error wrong
    | .name name => do return (code, name) :: (← differences place rest (code + 1))
    | _ => .error wrong

/-- The value of `Encoding` (table 109, 0x3c472cdc; 9.6.5.1, 0x21d46385; tables 112: 0x2d5067cb). -/
def readEncoding (place : Place) (object : Option Object) : Except Stop Encoding :=
  match object.map place.follow with
  | none => .ok {}
  -- Table D.1, 0x585bef5a: a name that no encoding has says nothing.
  | some (.name name) => .ok { base := if ["MacRomanEncoding", "WinAnsiEncoding", "MacExpertEncoding"].contains name then some name
                                 else none, isGiven := true }
  | some (.dictionary entries) => do
    let base := match Gen.Encoding.get place entries Gen.Encoding.BaseEncoding with | some (.name name) => some name | _ => none
    let own ← match Gen.Encoding.get place entries Gen.Encoding.Differences with
      | some (.array items) => differences place items 0
      | _ => pure []
    return { base, differences := own, isGiven := true }
  | some _ => .error wrong

/-- The name of a code in a Type 1 font (9.6.5.2, 0x55f089ac; table 112: 0x32715230, 0x1e8a5cae): the one that `Differences` has, or that of
the base, which without a name is the encoding of the program itself, and the standard one for a Latin font that is not in the file. -/
def nameOf? (encoding : Encoding) (isEmbedded isSymbolic : Bool) (program : Program) (code : Nat) : Except Stop (Option String) :=
  match encoding.differences.reverse.lookup code, encoding.base with
  | some name, _ => .ok (some name)
  | none, some base => .ok (nameIn? base code)
  | none, none =>
    if isEmbedded || isSymbolic then program.builtIn? (UInt8.ofNat code) else .ok (nameIn? "StandardEncoding" code)

/-- What characters are: by their names in the Adobe Glyph List, and by their numbers in a collection, which is known by its registry and
its ordering (9.10.2, 0x358545c8). The collections are Adobe-Japan1-7, Adobe-GB1-5, Adobe-CNS1-7, Adobe-Korea1-2 and Adobe-Japan2-0 (4.2:
0x551f6777, 0x1614ec85, 0x77806c07, 0xb49221f0, 0x103d22c9). -/
structure GlyphList where
  named? : String → Option Nat
  /-- A name can stand for several characters: such a glyph has a text, and no place among characters. -/
  textOf? : String → Option String := fun name => (named? name).map fun n => String.singleton (Char.ofNat n)
  /-- A character of a collection can be several code points in Unicode, too. -/
  ofCollection? : (registry ordering : String) → Nat → Option String := fun _ _ _ => none

/-- The code of a name in the encoding of Mac OS (9.6.5.4, 0x5af8e351): that of `MacRomanEncoding`, but with the entries of table 113, of
which the Euro stands where the other one has the sign for any currency. -/
def macOsCode? (name : String) : Option Nat :=
  match Gen.macOsRomanAdditions.find? (·.name == name) with
  | some one => some one.code
  | none => ((Gen.latinCharacters.find? (·.name == name)).bind (·.macRoman)).filter fun code => Gen.macOsRomanAdditions.all (·.code != code)

/-- The glyph of a code in a TrueType font (9.6.5.4: 0xdbfd71c7). With an encoding for a Latin font the code has a name (0x8747d5d5,
0x0bba04e5, 0xbb5e9490, 0x8157c4e5, 0x39e95d83, 0x8423aeb1), and that leads to a glyph through Unicode (0xed0d6834, 0x044e498e), or in a
program without a subtable for that through the codes of Mac OS (0x4b42fee8, 0xcf038772, 0x148ada77), and where this one has none by itself
(0xa6aacf68). Without any, and in a symbolic font, the code itself is looked up in the subtable for symbols, and only where there is none in
that for Mac OS (0x371eea64, 0xf7e31547, 0x222fbf13, 0x7c802147). -/
def trueTypeGlyph? (encoding : Encoding) (isSymbolic : Bool) (unicode : GlyphList) (program : Program) (code : Nat)
    : Except Stop (Option Nat) := do
  if encoding.isGiven && !isSymbolic then
    let some name := encoding.differences.reverse.lookup code <|> (encoding.base.bind (nameIn? · code)) <|> nameIn? "StandardEncoding" code
      | return none
    let hasUnicode ← program.hasMap 3 1
    let mapped ← match if hasUnicode then unicode.named? name else macOsCode? name with
      | some code => if hasUnicode then program.mapped? 3 1 code else program.mapped? 1 0 code
      | none => pure none
    if mapped.isSome then return mapped else program.postNamed? name
  else if ← program.hasMap 3 0 then [0, 0xF000, 0xF100, 0xF200].findSomeM? fun high => program.mapped? 3 0 (high + code)
  else program.mapped? 1 0 code

/-! ## What a string shows -/

/-- One glyph of a string: which one, how far it moves the place of the next, in text space of size 1, and what it says as text. -/
structure Shown where
  code : List UInt8
  /-- The glyph in the program, or the content stream of a font of type 3; nothing for a code without one. -/
  glyph : Option (Nat ⊕ Object)
  /-- Along the line (9.2.4: 0xf22e0601, 0xa45ad63c, 0x91afb47c, 0x2c76ac22). -/
  advance : Rat
  /-- From the origin for lines from left to right to that for lines from top to bottom (0xe7e74332, Figure 55). -/
  position : Rat × Rat := (0, 0)
  /-- The code is a single byte 32: only then words are spaced (9.3.3: 0xa0518965, 0x7adcfb97, 0xf0474992). -/
  isSpace : Bool
  text : Option String
deriving Inhabited

/-- The width of a code in a simple font (tables 109: 0xb4f1c341, 0x63edeb94, 0xa8d2ee86; 9.2.4: 0xf66eb1d1, 0xa8d2ee86, 0xb05e23b7), in
thousandths: that of the array, or the one for what the array lacks. A font of the fourteen can leave out the array, and then the program
says it (9.6.2.2). -/
def simpleWidth (descriptor : Descriptor) (firstChar : Nat) (widths : List Rat) (hasWidths : Bool) (own : Option Rat) (code : Nat) : Rat :=
  if hasWidths then if firstChar ≤ code then (widths[code - firstChar]?).getD descriptor.missingWidth else descriptor.missingWidth
  else own.getD descriptor.missingWidth

/-- The value for a character in `W` or `W2`: the first group that has it counts (9.7.4.3: 0x22d9c428, 0x8ecc0ade). -/
def inGroups? {α : Type} (groups : List (Nat × Nat × List α)) (character : Nat) : Option α :=
  groups.findSome? fun (first, last, values) =>
    if first ≤ character && character ≤ last then match values with
      | [one] => some one
      | values => values[character - first]?
    else none

def isVertical : Font → Bool
  | composite map .. => map.isVertical
  | _ => false

/-- The text of a glyph (9.10.2, 0x209a430b): what `ToUnicode` says of its code, or the character of its name. -/
def textOf? (toUnicode : Option CMap) (unicode : GlyphList) (code : List UInt8) (name : Option String) : Option String :=
  (toUnicode.bind (·.text? code)) <|> name.bind unicode.textOf?

/-- Whether a font is one of the two standard ones whose glyphs are no letters, and whose encoding is only in them (D.1: 0x80faeac9,
0x64402fa9). A file that lacks its program can also lack its descriptor, and nothing else says it then (9.6.2.2, 0xa2784ef3). -/
def hasOwnEncoding (name : String) : Bool := name == "Symbol" || name == "ZapfDingbats"

/-- The glyphs of a string (9.4.3: 0x2b39f8ef, 0x3eca6981, 0xfa1a2f8d; 9.1, 0xa756c525; 9.2.2, 0xba557521; 9.6.1: 0xf8cd7931, 0xe04a8fbd).
The mode of the CMap says which of the two metrics of a glyph count (9.2.4: 0x44617353, 0x7f27aead). -/
def glyphsOf (font : Font) (program : Program) (unicode : GlyphList) (string : ByteArray) : Except Stop (List Shown) :=
  match font with
  | simple kind name descriptor file encoding firstChar widths hasWidths toUnicode => string.toList.mapM fun c => do
    let code := c.toNat
    let isSymbolic := descriptor.isSymbolic || file.isNone && hasOwnEncoding name
    let name ← nameOf? encoding file.isSome isSymbolic program code
    let glyph ← match kind, name with
      -- 9.6.5.2: 0xbe9803cf, 0x2d62f5b5; 9.9.1, 0x8dbae9ef
      | .type1, some name =>
        let own ← program.named? name
        let other ← program.named? ".notdef"
        pure (some ((own <|> other).getD 0))
      | .type1, none => pure none
      -- 9.9.1, 0x24b82683
      | .trueType, _ => trueTypeGlyph? encoding isSymbolic unicode program code
    let own ← match glyph with
      | some glyph => if hasWidths then pure none else program.width? glyph
      | none => pure none
    return { code := [c], glyph := glyph.map .inl, isSpace := c == 32, text := textOf? toUnicode unicode [c] name
             advance := simpleWidth descriptor firstChar widths hasWidths own code / 1000 }
  | type3 matrix glyphs encoding firstChar widths _ toUnicode => .ok <| string.toList.map fun c =>
    -- 9.6.4: 0x04f0aad4, 0x15d551f3; 9.6.5.3, 0xf52c0294
    let name := encoding.reverse.lookup c.toNat
    -- Table 110: 0xe9b43919, 0x65d5b871, 0xff9a89fd, 0x872d5020
    let width := if firstChar ≤ c.toNat then (widths[c.toNat - firstChar]?).getD 0 else 0
    { code := [c], glyph := (name.bind fun name => glyphs.lookup name).map .inr, isSpace := c == 32
      text := textOf? toUnicode unicode [c] name, advance := width * matrix.a }
  | composite map _ _ file isTrueType toGlyph defaultWidth widths vertical verticals collection toUnicode =>
    (map.codes string.size string.toList).mapM fun (code, isKnown) => do
    -- 9.10.2, 0x45beffb8: whose characters the numbers are, the font's CMap says. Those of `Identity` are whatever the font says (9.7.3,
    -- 0xb1d9bf1b), also where the map is in the file. Else both have to name the same collection (0x27a4ef2c, 0x85986432), so this makes a
    -- difference only in a file that is wrong.
    let (registry, ordering) := (map.collection.filter (·.2 != "Identity")).getD collection
    let characterOf? := unicode.ofCollection? registry ordering
    -- 9.7.4.2: 0x9f12f889, 0x26edf098, 0xee2d3263, 0xb344fe95, 0xdcb360ee; 9.7.5.2, 0x1c8125a8; table 115: 0x84984048, 0x33686a9c; 9.9.1:
    -- 0x7122f0a4, 0x611af2d8
    let glyphFor? (character : Nat) : Except Stop (Option Nat) := do
      let glyph ← if !isTrueType then pure (if program.hasCids then program.ofCid? character else some character)
        else match toGlyph, file with
          | some table, some _ => match table[2 * character]?, table[2 * character + 1]? with
            | some high, some low => pure (some (256 * high.toNat + low.toNat))
            | _, _ => pure none
          | none, some _ => pure (some character)
          -- A TrueType font that is not in the file: the number has no meaning there, but the character that it stands for has (9.7.4.2:
          -- 0x5afd8b69, 0x39bcd804).
          | _, none => match (characterOf? character).map String.toList with
            -- With a sign behind it that says which of its forms is meant, a character has its usual form here. Those above FFFF are only in
            -- the subtable for all of Unicode.
            | some (code :: _) => program.mapped? 3 (if code.toNat < 0x10000 then 1 else 10) code.toNat
            | _ => pure none
      return glyph.filter (· < program.glyphs)
    let first := map.character code isKnown
    -- 9.7.6.2, 0x8e2d6ee1; 9.7.6.3, 0x4d113040; 9.7.4.2, 0x0474a32e
    let glyph ← match ← glyphFor? first with
      | some glyph => pure (some glyph)
      | none =>
        let other ← glyphFor? (map.substitute code fun _ => true)
        glyphFor? (map.substitute code fun _ => other.isSome)
    -- 9.7.4.2, 0xbc606fd7; 9.7.4.3: 0xa396eff4
    let width := (inGroups? widths first).getD defaultWidth
    let hangs : VerticalMetrics := (inGroups? verticals first).getD ⟨vertical.2, width / 2, vertical.1⟩
    return { code, glyph := glyph.map .inl, isSpace := code == [32]
             -- 9.10.2: `ToUnicode`, and then what the collection says of the character, whose number the font's CMap has given (0x9179d072,
             -- 0x587f439b, 0x454f1862).
             text := (toUnicode.bind (·.text? code)) <|> characterOf? first
             advance := (if map.isVertical then hangs.advance else width) / 1000
             position := if map.isVertical then (hangs.x / 1000, hangs.y / 1000) else (0, 0) }

/-! ## Reading -/

def number (place : Place) (table : Table) (entries : Dictionary) (entry : Entry) : Rat :=
  ((table.get place entries entry).bind Object.number?).getD 0

/-- `W` and `W2` (9.7.4.3: 0xa012e1a8, 0x1ff74254, 0xacbb6a8f, 0xc904dd1c, 0x584e77df, 0x88ce0bee, 0x053089fe, 0x87923515, 0x3525d5fb): a
character and an array with `size` numbers for each from it on, or two characters and `size` numbers for all between them. -/
def groups (place : Place) (size : Nat) : (fuel : Nat) → List Object → Except Stop (List (Nat × Nat × List (List Rat)))
  | _, [] => .ok []
  | 0, _ => .error wrong
  | fuel + 1, first :: second :: rest => do
    match place.follow first, place.follow second with
    | .integer first, .array values =>
      let some numbers := values.mapM fun value => (place.follow value).number? | throw wrong
      if first < 0 || numbers.length % size ≠ 0 then throw wrong
      let own := (List.range (numbers.length / size)).map fun i => (numbers.drop (i * size)).take size
      let others ← groups place size fuel rest
      return if own.isEmpty then others else (first.toNat, first.toNat + own.length - 1, own) :: others
    | .integer first, .integer last =>
      let some numbers := (rest.take size).mapM fun value => (place.follow value).number? | throw wrong
      if first < 0 || last < first || numbers.length ≠ size then throw wrong
      return (first.toNat, last.toNat, [numbers]) :: (← groups place size fuel (rest.drop size))
    | _, _ => throw wrong
  | _, _ => .error wrong

/-- What a font descriptor says, with the font program that it leads to. -/
def descriptorOf (place : Place) (object : Option Object) (limits : Limits) : Except Stop (Descriptor × Option ProgramFile) := do
  let some object := object | return ({}, none)
  let entries := (place.follow object).entries
  let get := Gen.FontDescriptor.get place entries
  let name := match get Gen.FontDescriptor.FontName with | some (.name name) => name | _ => ""
  let file (entry : Entry) : Except Stop (Option (Dictionary × ByteArray)) := match get entry with
    | some (.stream entries data) => do return some (entries, ← decoded place entries data limits)
    | none => return none
    | some _ => throw wrong
  let length (entries : Dictionary) (entry : Entry) : Nat := match Gen.FontFile.get place entries entry with
    | some (.integer n) => n.toNat
    | _ => 0
  let program ← match ← file Gen.FontDescriptor.FontFile, ← file Gen.FontDescriptor.FontFile2, ← file Gen.FontDescriptor.FontFile3 with
    -- 9.9.1: 0xd18cbce4, 0x103bbc67
    | some (own, data), none, none =>
      pure (some (.type1 data (length own Gen.FontFile.Length1) (length own Gen.FontFile.Length2) (length own Gen.FontFile.Length3)))
    | none, some (_, data), none => pure (some (.trueType data))
    | none, none, some (own, data) => match Gen.FontFile.get place own Gen.FontFile.Subtype with
      | some (.name subtype) => pure (some (.other subtype data))
      | _ => throw wrong
    | none, none, none => pure none
    | _, _, _ => throw wrong
  let own (entry : Entry) : Rat := number place Gen.FontDescriptor entries entry
  let stem (entry : Entry) : Option Rat := let thick := own entry; if thick = 0 then none else some thick
  return ({
    name, flags := ((get Gen.FontDescriptor.Flags).bind Object.flags?).getD 0
    family := match get Gen.FontDescriptor.FontFamily with | some (.string bytes) => some (textOf bytes) | _ => none
    stretch := match get Gen.FontDescriptor.FontStretch with | some (.name name) => some name | _ => none
    capHeight := own Gen.FontDescriptor.CapHeight, xHeight := own Gen.FontDescriptor.XHeight
    stemV := stem Gen.FontDescriptor.StemV, stemH := stem Gen.FontDescriptor.StemH
    averageWidth := own Gen.FontDescriptor.AvgWidth, greatestWidth := own Gen.FontDescriptor.MaxWidth
    box := (get Gen.FontDescriptor.FontBBox).bind place.rectangle?
    italicAngle := number place Gen.FontDescriptor entries Gen.FontDescriptor.ItalicAngle
    weight := (get Gen.FontDescriptor.FontWeight).bind Object.number?
    missingWidth := number place Gen.FontDescriptor entries Gen.FontDescriptor.MissingWidth
    ascent := number place Gen.FontDescriptor entries Gen.FontDescriptor.Ascent
    descent := number place Gen.FontDescriptor entries Gen.FontDescriptor.Descent
    leading := number place Gen.FontDescriptor entries Gen.FontDescriptor.Leading }, program)

/-- The font that a dictionary is (9.2.2: 0xb2f74cc8, 0x32afdd85; 9.5: 0xd975aa5d; 9.6.1, 0x6d2f28e7). A CIDFont by itself is none (9.7.4.1,
0x8395c34a). -/
def read (place : Place) (predefined : String → Option CMap) (object : Object) (limits : Limits := {}) : Except Stop Font := do
  let entries := (place.follow object).entries
  let subtype := match (place.find? entries "Subtype").map place.follow with | some (.name name) => name | _ => ""
  let toUnicode ← ((place.find? entries "ToUnicode").mapM (CMap.read place predefined limits limits.depth ·))
  let numbers (object : Option Object) := (object.bind (Function.numbers? place)).getD []
  match subtype with
  | "Type1" | "MMType1" | "TrueType" =>
    let get := Gen.Type1Font.get place entries
    let name := match get Gen.Type1Font.BaseFont with | some (.name name) => name | _ => ""
    let (descriptor, file) ← descriptorOf place (get Gen.Type1Font.FontDescriptor) limits
    let encoding ← readEncoding place (get Gen.Type1Font.Encoding)
    return .simple (if subtype == "TrueType" then .trueType else .type1) name descriptor file encoding
        (((get Gen.Type1Font.FirstChar).bind Object.natural?).getD 0)
      (numbers (get Gen.Type1Font.Widths)) (get Gen.Type1Font.Widths).isSome toUnicode
  | "Type3" =>
    let get := Gen.Type3Font.get place entries
    let some matrix := (get Gen.Type3Font.FontMatrix).bind place.matrix? | throw wrong
    let encoding ← readEncoding place (get Gen.Type3Font.Encoding)
    return .type3 matrix ((get Gen.Type3Font.CharProcs).map Object.entries
        |>.getD []) encoding.differences (((get Gen.Type3Font.FirstChar).bind Object.natural?).getD 0)
      (numbers (get Gen.Type3Font.Widths)) ((get Gen.Type3Font.Resources).map Object.entries) toUnicode
  | "Type0" =>
    let get := Gen.Type0Font.get place entries
    let some encoding := get Gen.Type0Font.Encoding | throw wrong
    let map ← CMap.read place predefined limits limits.depth encoding
    -- 9.7.6.2, 0x39fb5839; 9.7.4.1: 0x74a1305c, 0x89fa67d4
    let some (.array [descendant]) := get Gen.Type0Font.DescendantFonts | throw wrong
    let own := (place.follow descendant).entries
    let get := Gen.CidFont.get place own
    let isTrueType ← match get Gen.CidFont.Subtype with
      | some (.name "CIDFontType0") => pure false
      | some (.name "CIDFontType2") => pure true
      | _ => throw wrong
    let name := match get Gen.CidFont.BaseFont with | some (.name name) => name | _ => ""
    let (descriptor, file) ← descriptorOf place (get Gen.CidFont.FontDescriptor) limits
    -- 9.7.5.2, 0x4e7f1127; table 119, 0xa7fd50f8
    let toGlyph ← match get Gen.CidFont.CIDToGIDMap with
      | some (.stream entries data) => (decoded place entries data limits).map some
      | _ => pure none
    let array (entry : Entry) : List Object := match get entry with | some (.array items) => items | _ => []
    let widths ← groups place 1 (array Gen.CidFont.W).length (array Gen.CidFont.W)
    let verticals ← groups place 3 (array Gen.CidFont.W2).length (array Gen.CidFont.W2)
    -- 9.7.4.3: 0x0f7e5223, 0x14c590ef, 0xb8286a6f, 0x361d860c
    let vertical := match numbers (get Gen.CidFont.DW2) with | [y, advance] => (y, advance) | _ => (880, -1000)
    return .composite map name descriptor file isTrueType toGlyph (number place Gen.CidFont own Gen.CidFont.DW)
      (widths.map fun (a, b, values) => (a, b, values.flatten)) vertical
      (verticals.map fun (a, b, values) => (a, b, values.map fun one => match one with | [advance, x, y] => ⟨advance, x, y⟩ | _ => default))
      -- 9.7.2: 0x4191a699, 0xf70b18d7; 9.7.3: 0x97213c61, 0x609e170c
      (((get Gen.CidFont.CIDSystemInfo).map (CMap.collectionOf place)).getD ("", "")) toUnicode
  | _ => throw wrong

/-! ## Classes of glyphs (9.8.3) -/

/-- What a font has for one class of its glyphs in place of what holds for all, such as `Proportional` for the Latin ones (9.8.3.3:
0xa7662793, 0x253eddbf, 0x90f3ca56; table 122, 0xed84ae10). It has only metrics in it (0x288709c1). -/
def descriptorFor (place : Place) (descriptor : Dictionary) (glyphClass : String) : Dictionary :=
  let own :=
    (((Gen.CidFontDescriptor.get place descriptor Gen.CidFontDescriptor.FD).map Object.entries).bind (place.find? · glyphClass)).map
        fun object => (place.follow object).entries
  let others := ["FontFile", "FontFile2", "FontFile3", "Style", "Lang", "FD", "CIDSet"]
  (own.getD []).filter (fun (key, _) => !others.contains key) ++ descriptor

/-- The classes that a collection of characters has (table 123), by its registry and its ordering, such as `Adobe-Japan1`: whoever looks for
another font takes one for each that the file says something of. The list says what the names mean: letters that take a whole square
(0x232b8f17, 0xe71d831e) or half of one (0x7ff20d72), or that are as wide as they are (0x421473b2); signs (0x7612da84) and lines
(0x0fc8d101); Chinese characters (0xdc278279, 0x8f97bfff, 0x48655a02, 0x7ed09169), kana (0x309ab7b4, 0x01a83651, 0x20adb67d), hangul
(0x67c29c03) and the small ones beside others (0x643bd9c0). `Rot` is the same turned for a vertical line (0x9a0de58b, 0x1ae4c4b2,
0x6b5f66af, 0xc9858500, 0x3c820fd8). Two collections are only for old files, and one came with 2.0 (0x1baed47a, 0xc4a9c672, 0xbb592daa). -/
def classesOf (collection : String × String) : List String :=
  ((Gen.characterCollections.find? (·.names.contains s!"{collection.1}-{collection.2}")).map (·.classes)).getD []

/-- The classification of a font in `OS/2` (9.8.3.2, 0xcd6c0fb7): two bytes with its family, and ten that PANOSE has. -/
def panose? (place : Place) (descriptor : Dictionary) : Option (ByteArray × ByteArray) := do
  let style := (← Gen.CidFontDescriptor.get place descriptor Gen.CidFontDescriptor.Style).entries
  let .string bytes := place.follow (← place.find? style "Panose") | none
  guard (bytes.size = 12)
  return (bytes.extract 0 2, bytes.extract 2 12)

/-- Whether bold glyphs are to be heavier at small sizes, so that they still differ from others (9.8.2, 0x1ab17863). -/
def _root_.Pdf.Descriptor.forcesBold (descriptor : Descriptor) : Bool := descriptor.has 19


/-! ## Names of fonts in part (9.9.2) -/

/-- Whether a font is one of the fourteen that every viewer has a program for, or one that looks like it (9.6.2.2). -/
def isStandard (name : String) : Bool := Gen.standardFonts.contains name

/-- The name of a font that has only some of its glyphs: a tag of six capital letters and a plus sign before the name of the whole one
(0x093cf61c, 0xbca76402, 0xac923847; table 120: 0x09f832dd; table 122, 0xd27af2de). The names of the glyphs that are left are in `CharSet`
as in any PDF file, and `.notdef` is there without being named (table 120: 0x29974fe5, 0xd735a13a). -/
def withoutTag (name : String) : String × Bool :=
  let (tag, rest) := name.toList.splitAt 6
  match rest with
  | '+' :: own => if tag.length = 6 && tag.all fun c => 'A' ≤ c && c ≤ 'Z' then (String.ofList own, true) else (name, false)
  | _ => (name, false)

/-- The characters that a stream `CIDSet` has: a bit for each, the high one of a byte first (table 122: 0xa8fe4d25, 0xcd0a82dc, 0x18913880,
0x81a37039, 0xe80a50ac). -/
def isInSet (set : ByteArray) (character : Nat) : Bool := (set[character / 8]?).any fun byte => byte.toNat.testBit (7 - character % 8)

end Font

end Pdf
