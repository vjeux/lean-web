import Web.Characters

/-!
# Tests of what CSS Text asks of a character

The sub-project `unicode` has the properties and the case mappings themselves; here is what the steps of CSS Text 4 get of them.
-/

namespace Web.CharactersTest

open Characters

/-- The code points of a text. -/
def points (s : String) : List Nat := s.toList.map (·.toNat)

/-- What each character of a text becomes, one behind the other. -/
def all (to : Unicode.LetterCase) (language text : String) : List Nat :=
  let text := points text
  (List.range text.length).flatMap fun index => mapped text index to (points language)

/-- spec 022 FR8 (CSS Text 4, §2.1.1): `uppercase` and `lowercase` are the full mappings with the conditions of Unicode and of a language: `ß` becomes two letters, `İ` and `ı` are for Turkish, and the last
sigma of a word is another one. -/
theorem letters_in_another_case :
    all .upper "" "Straße" = points "STRASSE" ∧ all .upper "" "ŉ" = points "ʼN" ∧ all .upper "" "iı" = points "II" ∧ all .upper "tr" "iı" = points "İI" ∧ all .upper "TR-tr" "i" = points "İ" ∧
      all .lower "" "ΟΔΟΣ ΣΑΣ" = points "οδος σας" ∧ all .lower "tr" "Iİ" = points "ıi" ∧ all .lower "az" "I" = points "ı" ∧ all .lower "de" "I" = points "i" ∧ all .title "" "ǆ" = points "ǅ" := by
  decide +kernel

/-- spec 022 FR8 (CSS Text 4, §2.1.2): `full-width` gives a character the form that its `Decomposition_Mapping` leads to, with `<wide>` or `<narrow>`, a space that of an ideograph, and a letter without one
stays. -/
theorem wide_forms :
    (points "Aa~ ¢₩ｱä").map fullWidth = points "Ａａ～　￠￦アä" ∧ [0xFF9E, 0xFFA1].map fullWidth = [0x3099, 0x3131] := by
  decide +kernel

/-- spec 022 FR8 (CSS Text 4, Appendix E): the properties of a character have the short names of the Unicode Character Database, and one that only a single script uses with others, by its extensions, is of
that script. -/
theorem properties_of_characters :
    (points "aA1 -(«»_漢").map categoryOf = [n%"Ll", n%"Lu", n%"Nd", n%"Zs", n%"Pd", n%"Ps", n%"Pi", n%"Pf", n%"Pc", n%"Lo"] ∧ (points "aя漢あア한1").map scriptOf = [n%"Latn", n%"Cyrl", n%"Hani", n%"Hira", n%"Kana", n%"Hang", n%"Zyyy"] ∧
      (points "a漢Ａｱ¡").map widthOf = [n%"Na", n%"W", n%"F", n%"H", n%"A"] ∧ [0x200B, 0xAD, 0x2060, 0x61].map isIgnorable = [true, true, true, false] := by
  decide +kernel

end Web.CharactersTest
