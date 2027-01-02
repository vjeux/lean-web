import Pdf.Adobe.Gen.Glyphs
import Pdf.Graphics.Font
import Std.Data.HashMap

/-!
# The characters of glyphs by their names (ISO 32000-2, 9.10.2)

Adobe's two lists. No name of ITC Zapf Dingbats is in the other list as another character, so both are asked for any font.
-/

namespace Pdf.Adobe

/-- The value of hexadecimal digits. -/
def number? (digits : String) : Option Nat :=
  digits.toList.foldlM (init := 0) fun n c => if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
    else if 'A' ≤ c && c ≤ 'F' then some (16 * n + (c.toNat - 'A'.toNat + 10)) else none

/-- One line of a list: a name, and the numbers of its characters. -/
def line? (text : String) : Option (String × List Nat) := match text.splitOn ";" with
  | [name, numbers] => ((numbers.splitOn " ").mapM number?).map (name, ·)
  | _ => none

def read (list : String) : List (String × List Nat) := (list.splitOn "\n").filterMap line?

/-- All names with their characters. -/
def names : Std.HashMap String (List Nat) := .ofList (read Gen.dingbats ++ read Gen.glyphs)

/-- All names of each character. -/
def byCharacter : Std.HashMap Nat (List String) := names.fold (init := {}) fun all name characters => match characters with
  | [character] => all.insert character (name :: all.getD character [])
  | _ => all

/-- Both lists for whoever reads fonts. -/
def glyphList : Font.GlyphList where
  named? name := match names[name]? with | some [character] => some character | _ => none
  textOf? name := names[name]?.map fun characters => String.ofList (characters.map Char.ofNat)
  namesOf character := (byCharacter.getD character []).mergeSort

/-- spec 070 FR10: every line of both lists is a name with its characters, no name is in both with other characters, and what is in none
has none. -/
def lists_are_read : Bool :=
  (read Gen.glyphs).length == 4281 && (read Gen.dingbats).length == 201 && names.size == 4482 && names["Aacute"]? == some [0xC1]
    && names["daletfinalkaf"]?.isNone && names["a10"]? == some [0x2721] && names["zukatakana"]? == some [0x30BA]
    && glyphList.named? "dalethatafpatah" == none && glyphList.textOf? "dalethatafpatah" == some "\u05D3\u05B2"
    && glyphList.named? "A" == some 0x41

#guard lists_are_read

end Pdf.Adobe
