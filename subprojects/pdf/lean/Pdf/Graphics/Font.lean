import Pdf.Graphics.ProgramFile
import Pdf.Graphics.SimpleFont

/-!
# Fonts (ISO 32000-2, 9.5 to 9.10)

A font is a dictionary that says how the bytes of a string choose glyphs and how far each of them moves the place for the next (0x4e73605e,
0xf4f586ea; 9.2.1: 0x56f36abe; 9.2.2, 0xda877d48). Those whose codes are single bytes are in `SimpleFont`.
-/

namespace Pdf

open Raster (Point Transform)

/-- A font. One of type 0 is composite, and all others are simple (9.5, 0xa7c7ddc0). -/
inductive Font where
  | simple (font : SimpleFont)
  /-- Type 3 (9.6.4). -/
  | type3 (font : Type3Font)
  /-- Type 0 (9.7.1: 0x6b1ce8b1, 0xbf846a4a; 9.7.2: 0xcbfe8ba4, 0x32724bbd, 0xf7fce529): a CMap and one font with characters by numbers. -/
  | composite (map : CMap) (name : String) (descriptor : Descriptor) (file : Option ProgramFile) (isTrueType : Bool)
      (toGlyph : Option ByteArray) (defaultWidth : Rat)
      (widths : List (Nat × Nat × List Rat)) (vertical : Rat × Rat) (verticals : List (Nat × Nat × List VerticalMetrics))
          (collection : String × String) (toUnicode : Option CMap) (viewer : Option Profile)
deriving Inhabited

namespace Font

/-- The value for a character in `W` or `W2`: the first group that has it counts (9.7.4.3: 0x22d9c428, 0x8ecc0ade). -/
def inGroups? {α : Type} (groups : List (Nat × Nat × List α)) (character : Nat) : Option α :=
  groups.findSome? fun (first, last, values) =>
    if first ≤ character && character ≤ last then match values with
      | [one] => some one
      | values => values[character - first]?
    else none

/-- Who shows it on a screen, or nothing for another device. -/
def viewer? : Font → Option Profile
  | simple font => font.viewer
  | type3 font => font.viewer
  | composite (viewer := viewer) .. => viewer

/-- Whether its lines go down, which only those of a composite font can (9.2.4, 0x08737b64). -/
def isVertical : Font → Bool
  | composite map .. => map.isVertical
  | _ => false


/-- The glyphs of a string (9.4.3: 0x2b39f8ef, 0x3eca6981, 0xfa1a2f8d; 9.1, 0xa756c525; 9.2.2, 0xba557521; 9.6.1: 0xf8cd7931, 0xe04a8fbd).
The mode of the CMap says which of the two metrics of a glyph count (9.2.4: 0x44617353, 0x7f27aead).

In a simple font each byte is a code (9.2.2, 0xcf83a6be), one of 256 (9.6.1, 0x34d35631), and the codes of a composite one are its CMap's (9.2.2, 0xb78b58a6). A string can have any number of them, also
none (9.4.3, 0x527690be). -/
def glyphsOf (font : Font) (program : Program) (unicode : GlyphList) (string : ByteArray) : Except Stop (List Shown) :=
  match font with
  | simple font => string.toList.mapM (font.shown program unicode)
  | type3 font => string.toList.mapM (font.shown unicode)
  | composite map _ _ file isTrueType toGlyph defaultWidth widths vertical verticals collection toUnicode viewer =>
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
    -- 9.7.6.2, 0x8e2d6ee1; 9.7.6.3, 0x4d113040; 9.7.4.2, 0x0474a32e. On a screen nothing is shown for a character without a glyph, as in both viewers
    -- (`docs/spec-issues/pdf-characters-without-a-glyph.md`).
    let glyph ← match ← glyphFor? first with
      | some glyph => pure (some glyph)
      | none => if viewer.isSome then pure none else do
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

/-- What a font descriptor says (table 109, 0xcefe2695), with the font program that it leads to, where that is in the file (9.5, 0x9b92fa65). -/
def descriptorOf (place : Place) (object : Option Object) (limits : Limits) (isForScreen : Bool := false) : Except Stop (Descriptor × Option ProgramFile) := do
  let some object := object | return ({}, none)
  let entries := (place.follow object).entries
  let get := Gen.FontDescriptor.get place entries
  let name := match get Gen.FontDescriptor.FontName with | some (.name name) => name | _ => ""
  let program ← if isForScreen then ProgramFile.readOnScreen? place entries limits else ProgramFile.read? place entries limits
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

/-- The font that a dictionary is (9.2.2: 0xb2f74cc8, 0x32afdd85; 9.5: 0xd975aa5d; 9.6.1, 0x6d2f28e7), also what its program is, where it says that (9.2.2, 0xde8624a5). A CIDFont by itself is none (9.7.4.1,
0x8395c34a).

`Subtype` says of which kind it is (9.2.1, 0x958f713d; table 108), and any other word than these is wrong (9.5, 0x0033dd89):

- `Type0` has its glyphs in a CIDFont below it (table 108, 0x11a164cd), which is `CIDFontType0` with outlines of CFF (0x92d7aa74) or `CIDFontType2` with those of TrueType (0x610240b5).
- `Type1` has glyphs as Type 1 makes them (0x9078fa8d). `MMType1` is an instance of a font with several masters (0xc4580050), and its dictionary is read as that of `Type1` (9.6.2.3, 0x1337d4ea).
- `TrueType` is for these programs (table 108, 0xdf35a8e3; 9.6.3, 0x386c23d2), with the same entries, too (0xb9a7bc8e).
- `Type3` has content streams for glyphs (table 108, 0x902f6aad). -/
def read (place : Place) (predefined : String → Option CMap) (object : Object) (limits : Limits := {}) (viewer : Option Profile := none) : Except Stop Font := do
  let entries := (place.follow object).entries
  let subtype := match (place.find? entries "Subtype").map place.follow with | some (.name name) => name | _ => ""
  -- Tables 109 and 110, 0x94b39866
  let toUnicode ← ((place.find? entries "ToUnicode").mapM (CMap.read place predefined limits limits.depth ·))
  let numbers (object : Option Object) := (object.bind (Function.numbers? place)).getD []
  let simple : Except Stop Font := do
    let (descriptor, file) ← descriptorOf place (Gen.Type1Font.get place entries Gen.Type1Font.FontDescriptor) limits viewer.isSome
    return .simple (← SimpleFont.read place viewer subtype entries descriptor file toUnicode)
  match subtype with
  | "Type1" | "MMType1" | "TrueType" => simple
  | "Type3" => return .type3 (← Type3Font.read place viewer entries toUnicode limits)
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
    let (descriptor, file) ← descriptorOf place (get Gen.CidFont.FontDescriptor) limits viewer.isSome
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
      (((get Gen.CidFont.CIDSystemInfo).map (CMap.collectionOf place)).getD ("", "")) toUnicode viewer
  -- Without a name for its kind Firefox's viewer shows nothing in the font, and Chromium's does what both do with a name that nobody knows here, such as that of a CIDFont.
  | "" => match viewer with
    | some .chromium => simple
    | some .firefox => return .type3 { matrix := {}, resources := none, viewer }
    | _ => throw wrong
  | _ => if viewer.isNone then throw wrong else simple

/-! ## Classes of glyphs (9.8.3) -/

/-- What a font has for one class of its glyphs in place of what holds for all, such as `Proportional` for the Latin ones (9.8.3.3:
0x109690d2, 0xa7662793, 0x253eddbf, 0x90f3ca56; table 122: 0x1b5478d8, 0xed84ae10). It has only metrics in it (0x288709c1). -/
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

/-- The classification of a font in `OS/2` (table 122, 0x6366dbfd; 9.8.3.2: 0x3f763fa3, 0xcd6c0fb7), the one thing that `Style` has (0x33a13c23): two bytes with its family (0x38b18efb), and ten that
PANOSE has (0xbca3f035). -/
def panose? (place : Place) (descriptor : Dictionary) : Option (ByteArray × ByteArray) := do
  let style := (← Gen.CidFontDescriptor.get place descriptor Gen.CidFontDescriptor.Style).entries
  let .string bytes := place.follow (← place.find? style "Panose") | none
  guard (bytes.size = 12)
  return (bytes.extract 0 2, bytes.extract 2 12)

/-- Whether bold glyphs are to be heavier at small sizes, so that they still differ from others (9.8.2, 0x1ab17863). This only says what the file says: nothing makes a glyph heavier here
(`docs/open-points.md`). -/
def _root_.Pdf.Descriptor.forcesBold (descriptor : Descriptor) : Bool := descriptor.has 19


/-! ## Names of fonts in part (9.9.2) -/

/-- Whether a font is one of the fourteen that every viewer has a program for, or one that looks like it (9.6.2.2). -/
def isStandard (name : String) : Bool := Gen.standardFonts.contains name

/-- The name of a font that has only some of its glyphs, by which it differs from a whole one (9.9.2, 0xae26454f): a tag of six capital letters and a plus sign before the name of the whole one
(0x093cf61c, 0xbca76402, 0xac923847; table 120: 0x09f832dd; table 122, 0xd27af2de). The names of the glyphs that are left are in `CharSet`
as in any PDF file, and `.notdef` is there without being named (table 120: 0x29974fe5, 0xd735a13a). -/
def withoutTag (name : String) : String × Bool :=
  let (tag, rest) := name.toList.splitAt 6
  match rest with
  | '+' :: own => if tag.length = 6 && tag.all fun c => 'A' ≤ c && c ≤ 'Z' then (String.ofList own, true) else (name, false)
  | _ => (name, false)

/-- The characters that a stream `CIDSet` has: a bit for each, the high one of a byte first (table 122: 0x3c4ce4c4, 0xa8fe4d25, 0xcd0a82dc, 0x18913880,
0x81a37039, 0xe80a50ac). -/
def isInSet (set : ByteArray) (character : Nat) : Bool := (set[character / 8]?).any fun byte => byte.toNat.testBit (7 - character % 8)

end Font

end Pdf
