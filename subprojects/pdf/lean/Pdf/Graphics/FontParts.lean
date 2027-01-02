import Pdf.Graphics.CMap
import Pdf.Gen.Constants
import Raster.Curve
import Pdf.Graphics.Geometry

/-!
# What fonts are made of (ISO 32000-2, 9.5 to 9.10 and annex D)

The shapes are in a font program (9.1, 0x0dfd70c8; 9.2.1: 0x3ba55694, 0x539c5b73), which another library reads: here it is a `Program`. What a font dictionary makes of it is in `SimpleFont` and
in `Font`.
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
  /-- The glyph for a code in a subtable of `cmap`, by its platform and its encoding (9.6.5.4: 0x3af81395). -/
  mapped? : (platform encoding code : Nat) → Except Stop (Option Nat) := fun _ _ _ => .ok none
  /-- Whether the program has such a subtable. -/
  hasMap : (platform encoding : Nat) → Except Stop Bool := fun _ _ => .ok false
  /-- The glyph with a name in `post` (9.6.5.4: 0xe669c871, 0xf72a0c55). -/
  postNamed? : String → Except Stop (Option Nat) := fun _ => .ok none
  /-- The names of its glyphs, in `post` or in CFF data. -/
  names : Thunk (List String) := Thunk.pure []
  /-- Its outlines are those of TrueType. -/
  isTrueType : Bool := false
  /-- What is against the text in it, if something is that the viewers of browsers pass over. -/
  refused : Option Stop := none
  /-- The glyph of a character of a collection, where the program is one with such characters (9.7.4.2, 0x37b6aa39). -/
  ofCid? : Nat → Option Nat := fun _ => none
  hasCids : Bool := false
  glyphs : Nat
  /-- The outline of a glyph as a path, filled by the rule of the winding number. -/
  outline? : Nat → Except Stop (Option Raster.Path) := fun _ => .ok none
  /-- How far a glyph moves: 1000 is 1 in text space. -/
  width? : Nat → Except Stop (Option Rat) := fun _ => .ok none
  /-- How high and how low its letters go, as a descriptor has it (table 120), for a standard font that has none (9.6.2.2). -/
  ascent : Rat := 0
  descent : Rat := 0
  matrix : Transform

/-- What is known of a font without its program (9.8.1: 0x1a65f989, 0xeecb7a6e, 0x4e31ef0a), such as its name, its weight and its angle (table 120: 0xf1ebe4af, 0xbf635bc5, 0x6c5f490d; 0x103e5174, 0xe96aed04, 0xf1c218d0, 0x078fed27,
0x18d797a4, 0xd3f9ffec, 0xa5c4960e, 0xf99fb0ac, 0x8c17a1b3, 0xe305bdf0). It is for whoever has to look for another font. The language of a
font is a tag of BCP 47 (table 122, 0x77e444f8). A box of zeros says nothing (table 110: 0x73cb29db, 0x1c5a01ab). What it says is for all
glyphs, unless a class of them has something else (9.8.3.3, 0xaa00a19a). -/
structure Descriptor where
  name : String := ""
  /-- 9.8.2: 0xb6c98f0d, 0x8d98aace; table 120, 0x5e13d50d. -/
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

/-- Whether a flag is set, by its place in table 121. The lowest bit has place 1 (9.8.2, 0x4f766cfe). -/
def Descriptor.has (descriptor : Descriptor) (place : Nat) : Bool := descriptor.flags.testBit (place - 1)

/-- What the flags say of a font, each by its name in table 121 (Figure 63). -/
def Descriptor.characteristics (descriptor : Descriptor) : List String := Gen.fontFlags.filterMap fun flag =>
  if descriptor.has flag.bits.1 then flag.name else none

/-- Whether some glyphs are not of the Latin set (9.8.2: 0x16e6cc6b, 0xe4e067ea, 0x17224cf9, 0x8ce8474b; table 121: 0x54598d11, 0xa5186d6f, 0x8f5b82a6; 9.6.5.1,
0x95fb8269). The flag for a font that keeps to that set, bit 6, says the opposite, and isn't asked (9.8.2, 0xc45e0889; table 121, 0x504247c9). -/
def Descriptor.isSymbolic (descriptor : Descriptor) : Bool := descriptor.has 3

/-- A font program as a file has it: how whoever reads tables 120, 124 and 125 hands it on. `SimpleFont` and `Font` only ask whether there is one. -/
inductive ProgramFile where
  | type1 (data : ByteArray) (clear encrypted fixed : Nat)
  | trueType (data : ByteArray)
  | other (subtype : String) (data : ByteArray)
  /-- One that the text refuses for the place where it stands. A screen shows it all the same. -/
  | refused (data : ByteArray)
deriving Inhabited

/-- How each byte of a simple font chooses a glyph. -/
inductive SimpleKind where
  /-- `Type1` and `MMType1` (9.6.2; 9.6.2.3: 0xb9f5d21b, 0x7308e22a, 0x3293f5ec). -/
  | type1
  /-- `TrueType` (9.6.3: 0x71383b1b, 0x7b4a6e1b). -/
  | trueType
deriving Repr, DecidableEq

/-- The metrics of a character in a CIDFont for lines that go down, which it has beside its width (9.2.4, 0x14938ce9), in thousandths of text space (9.7.4.3). Only `W2` and `DW2` have them, never the font program
(9.9.1: 0x2e8326d4, 0x8636b764). -/
structure VerticalMetrics where
  /-- How far down the next glyph is, and where the origin for these lines is from the one for horizontal lines (9.2.4, 0x3fa59043). -/
  advance : Rat
  x : Rat
  y : Rat
deriving Repr, DecidableEq, Inhabited

namespace Font

def wrong : Stop := .wrong ⟨0, .font⟩

/-! ## Encodings with a name (annex D) -/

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

/-! ## Characters -/

/-- What characters are: by their names in the Adobe Glyph List, and by their numbers in a collection, which is known by its registry and
its ordering (9.10.2, 0x358545c8). The collections are Adobe-Japan1-7, Adobe-GB1-5, Adobe-CNS1-7, Adobe-Korea1-2 and Adobe-Japan2-0 (4.2:
0x551f6777, 0x1614ec85, 0x77806c07, 0xb49221f0, 0x103d22c9). -/
structure GlyphList where
  named? : String → Option Nat
  /-- A name can stand for several characters: such a glyph has a text, and no place among characters. -/
  textOf? : String → Option String := fun name => (named? name).map fun n => String.singleton (Char.ofNat n)
  /-- All names that stand for a character. -/
  namesOf : Nat → List String := fun _ => []
  /-- How wide a glyph with a name is in the standard font that Firefox's viewer takes the widths of for a font with this name. -/
  widthIn? : (font name : String) → Option Nat := fun _ _ => none
  /-- A character of a collection can be several code points in Unicode, too. -/
  ofCollection? : (registry ordering : String) → Nat → Option String := fun _ _ _ => none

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

/-- The text of a glyph (9.10.2, 0x209a430b): what `ToUnicode` says of its code, or the character of its name. -/
def textOf? (toUnicode : Option CMap) (unicode : GlyphList) (code : List UInt8) (name : Option String) : Option String :=
  (toUnicode.bind (·.text? code)) <|> name.bind unicode.textOf?

end Font

end Pdf
