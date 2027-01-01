import Pdf.Graphics.Font

/-!
# From the bytes of a string to glyphs (ISO 32000-2, 9.6.5, 9.7.5 and annex D)

Programs that have what each case is about, and nothing else.
-/

namespace Pdf.FontTest

open Font

/-! ## Names of codes -/

/-- spec 070 FR10: the codes that the notes of annex D.2 say something of, in each of its encodings (0x697d1367): a space at 312 (octal) in
`MacRomanEncoding` and at 240 in `WinAnsiEncoding`, the soft hyphen at 255 there, and a bullet for what nothing has. -/
theorem notes_on_codes :
    nameIn? "MacRomanEncoding" 0o312 = some "space" ∧ nameIn? "MacRomanEncoding" 0o40 = some "space"
      ∧ nameIn? "MacRomanEncoding" 0o255 = none
      ∧ nameIn? "WinAnsiEncoding" 0o240 = some "space" ∧ nameIn? "WinAnsiEncoding" 0o255 = some "hyphen"
      ∧ nameIn? "WinAnsiEncoding" 0o201 = some "bullet" ∧ nameIn? "WinAnsiEncoding" 0o37 = none
      ∧ nameIn? "StandardEncoding" 0o312 = some "ring" := by decide +kernel

/-- spec 070 FR10: Mac OS has its own code for each name (9.6.5.4, 0x5af8e351): those of `MacRomanEncoding`, those of table 113, and at 219
the Euro, so that the sign for any currency has none. -/
theorem codes_of_mac_os :
    macOsCode? "A" = some 65 ∧ macOsCode? "Euro" = some 219 ∧ macOsCode? "currency" = none ∧ macOsCode? "notequal" = some 173
      ∧ macOsCode? "nobody" = none := by decide +kernel

/-! ## Glyphs of a TrueType font (9.6.5.4) -/

/-- A program with these subtables of `cmap`, each with its codes and their glyphs, and these names in `post`. -/
def program (maps : List ((Nat × Nat) × List (Nat × Nat))) (names : List (String × Nat) := []) : Program where
  mapped? platform encoding code := .ok ((maps.lookup (platform, encoding)).bind (·.lookup code))
  hasMap platform encoding := .ok (maps.lookup (platform, encoding)).isSome
  postNamed? name := .ok (names.lookup name)
  glyphs := 1000
  matrix := {}

/-- Some names of the Adobe Glyph List. -/
def unicode : GlyphList := { named? := fun name => [("A", 0x41), ("Euro", 0x20AC), ("currency", 0xA4)].lookup name }

/-- spec 070 FR10: how a code finds its glyph, by which subtables the program has: with an encoding by Unicode where there is a subtable for
it, by Mac OS only where there is none, and by its name in `post` where neither has it; without one, or in a symbolic font, by the code
itself in the subtable for symbols, from one of its four beginnings, and only without that in the one for Mac OS. -/
def codes_find_their_glyphs : Bool :=
  let win : Encoding := { base := some "WinAnsiEncoding", isGiven := true }
  let mac : Encoding := { base := some "MacRomanEncoding", isGiven := true }
  let glyph (encoding : Encoding) (isSymbolic : Bool) (own : Program) (code : Nat) :=
    (trueTypeGlyph? encoding isSymbolic unicode own code).toOption.join
  let names : List (String × Nat) := [("A", 7), ("B", 8), ("currency", 9)]
  glyph win false (program [((3, 1), [(0x41, 1)]), ((1, 0), [(65, 2), (66, 3)])] names) 65 == some 1
    -- `B` is in no list here, so Unicode has nothing of it, and then its name counts and not the other subtable.
    && glyph win false (program [((3, 1), [(0x41, 1)]), ((1, 0), [(65, 2), (66, 3)])] names) 66 == some 8
    && glyph win false (program [((3, 1), [(0x42, 1)])]) 65 == none
    && glyph win false (program [((1, 0), [(65, 2)])] names) 65 == some 2 && glyph win false (program [] names) 65 == some 7
    -- 219 is the sign for any currency in `MacRomanEncoding`, and the Euro on Mac OS.
    && glyph mac false (program [((1, 0), [(219, 4)])] names) 219 == some 9
    && glyph { mac with differences := [(219, "Euro")] } false (program [((1, 0), [(219, 4)])] names) 219 == some 4
    && glyph {} false (program [((3, 0), [(0xF041, 5)]), ((1, 0), [(65, 2), (66, 3)])]) 65 == some 5
    && glyph {} false (program [((3, 0), [(0xF041, 5)]), ((1, 0), [(65, 2), (66, 3)])]) 66 == none
    && glyph win true (program [((3, 0), [(65, 6)]), ((3, 1), [(0x41, 1)])]) 65 == some 6
    && glyph {} false (program [((1, 0), [(66, 3)])]) 66 == some 3

#guard codes_find_their_glyphs

/-- spec 070 FR10: a TrueType font with characters by numbers that is not in the file has its glyphs by what these are in Unicode (9.7.4.2): the first
code point of a character that has a sign for its form behind it, and in the subtable for all of Unicode what is above FFFF. -/
def fonts_elsewhere_have_glyphs_by_characters : Bool :=
  let font (file : Option ProgramFile) (ordering : String) : Font :=
    .composite (.identity false) "Mincho" {} file true none 1000 [] (880, -1000) [] ("Adobe", ordering) none
  let own := program [((3, 1), [(0x3042, 5), (0x559D, 6)]), ((3, 10), [(0x3042, 7), (0x2000B, 8)])]
  let unicode : GlyphList := { unicode with ofCollection? := fun registry ordering character =>
    if registry == "Adobe" && ordering == "Japan1" then [(843, "あ"), (7651, "\u559D\uFE00"), (13839, "𠀋")].lookup character else none }
  let glyphs (font : Font) : Option (List (Option (Nat ⊕ Object))) :=
    ((font.glyphsOf own unicode ⟨#[3, 75, 29, 227, 54, 15, 0, 9]⟩).toOption).map (·.map (·.glyph))
  glyphs (font none "Japan1") == some [some (.inl 5), some (.inl 6), some (.inl 8), none]
    && glyphs (font none "GB1") == some [none, none, none, none]
    -- In the file the number is that of the glyph. This one has 1,000, and for all others that of the character 0 stands (9.7.6.3).
    && glyphs (font (some (.trueType .empty)) "Japan1") == some [some (.inl 843), some (.inl 0), some (.inl 0), some (.inl 9)]

#guard fonts_elsewhere_have_glyphs_by_characters

/-! ## CMaps (9.7.5) -/

/-- A CMap in a stream. -/
def cmap (draws : String) (entries : Dictionary := []) : Object :=
  .stream ([("Type", .name "CMap"), ("CMapName", .name "Own")] ++ entries) draws.toUTF8

/-- spec 070 FR10: a CMap that another one stands below has all of that but for what it says itself, whether its data name it, too, or only
its dictionary does (table 118, 0x81515590), and which way its lines go it says itself. -/
def cmaps_go_on_from_others : Bool :=
  let first := cmap "1 begincodespacerange <00> <FF> endcodespacerange 1 begincidrange <41> <43> 10 endcidrange /WMode 1 def"
  let own := "1 begincidchar <42> 99 endcidchar"
  let characters (object : Object) : Option (List Nat × Bool) :=
    (CMap.read { version := ⟨2, 0⟩ } (fun _ => none) {} 10 object).toOption.map fun map =>
      ([0x41, 0x42, 0x43, 0x44].map fun code => map.character [code] (map.next [code]).2, map.isVertical)
  characters first == some ([10, 11, 12, 0], true)
    && characters (cmap own [("UseCMap", first)]) == some ([10, 99, 12, 0], false)
    && characters (cmap ("/First usecmap " ++ own) [("UseCMap", first)]) == some ([10, 99, 12, 0], false)
    && (CMap.read { version := ⟨2, 0⟩ } (fun _ => none) {} 10 (cmap ("/First usecmap " ++ own))).toOption.isNone

#guard cmaps_go_on_from_others

/-- spec 070 FR10, FR11: `cidrange` and `bfrange` match contiguous integer codes across byte boundaries, not only rectangular byte boxes. -/
def cmap_mapping_ranges_are_contiguous : Bool :=
  let src := cmap ("1 begincodespacerange <0000> <FFFF> endcodespacerange "
    ++ "1 begincidrange <1020> <1140> 1 endcidrange "
    ++ "1 beginbfrange <1020> <1140> <0041> endbfrange")
  match (CMap.read { version := ⟨2, 0⟩ } (fun _ => none) {} 10 src).toOption with
  | some map =>
    let code : List UInt8 := [0x10, 0x50]
    map.character code (map.next code).2 == 49 && map.text? code == some "q"
  | none => false

#guard cmap_mapping_ranges_are_contiguous

/-- spec 070 FR10: in a range for text the last byte goes up with the codes, and from FF on the one before it goes up, too, as in Adobe's list of
the characters of GB1, where 5873 to 58FF (hexadecimal) are 3474 to 3500. A text of several characters has its last one go up. -/
def ranges_of_text_go_on : Bool :=
  let text (range : String) (code : List UInt8) : Option String :=
    match CMap.read { version := ⟨2, 0⟩ } (fun _ => none) {} 10 (cmap ("1 begincodespacerange <0000> <FFFF> endcodespacerange 1 beginbfrange "
      ++ range ++ " endbfrange")) with
    | .ok map => map.text? code
    | .error _ => none
  text "<5873> <58FF> <3474>" [0x58, 0x73] == some "\u3474" && text "<5873> <58FF> <3474>" [0x58, 0xFE] == some "\u34FF"
    && text "<5873> <58FF> <3474>" [0x58, 0xFF] == some "\u3500" && text "<0005> <0006> <00660069>" [0, 6] == some "fj"
    && text "<0005> <0006> <D83CDDFF>" [0, 6] == some (String.singleton (Char.ofNat 0x1F200)) && text "<0005> <0006> <0041>" [0, 7] == none

#guard ranges_of_text_go_on

end Pdf.FontTest
