# UAX #50 and UAX #53

4 statements, each written from its sentence before any program ran on it, as they were then. `Unicode/Rendering/OrientationTest.lean` and `Unicode/Rendering/ArabicMarksTest.lean` have them as they are now.

2 of UAX #50, before there was Lean for it, on Jan 2 2027, 00:18 by the clock of this machine, and 2 of UAX #53, on Jan 1, 22:57. The first run held all 4.

```text
/-- spec 061 FR9: UAX #50 §3.1/table-1: a letter of Hiragana stands upright, a Latin one is rotated, an ideographic comma has a glyph of its own and is upright without it, and so has an angle bracket, which is rotated without it. -/
theorem values_by_table_1 :
    [0x3042, 0x41, 0x3001, 0x2329].map reference.verticalOrientation = [.Upright, .Rotated, .Transformed_Upright, .Transformed_Rotated] ∧
    [VerticalOrientation.Upright, .Rotated, .Transformed_Upright, .Transformed_Rotated].map (fun v => (v.isUpright, v.isTransformed)) = [(true, false), (false, false), (true, true), (false, true)] := by
  decide +kernel

/-- spec 061 FR9: UAX #50 §3.2.1/requirement-1, §3.2.1/prose-2 and §3.2.1/prose-3: a cluster goes by its first character, whatever its marks have: a letter with an accent, and a Hiragana letter with an accent that is rotated alone; an enclosing mark makes the whole of it upright, also behind another mark and where the first character has a glyph
of its own; and a mark that only takes no room does not. -/
theorem clusters_by_their_first_character :
    [[0x61, 0x301], [0x3042, 0x301], [0x3001, 0x301], [0x2329]].map reference.clusterOrientation? = [some .Rotated, some .Upright, some .Transformed_Upright, some .Transformed_Rotated] ∧
    [[0x61, 0x20DD], [0x61, 0x301, 0x20DD], [0x2329, 0x20DD], [0x3001, 0x20E3], [0x20DD]].map reference.clusterOrientation? = .replicate 5 (some .Upright) ∧
    [[0x61, 0x20D0], [0x20D0], []].map reference.clusterOrientation? = [some .Rotated, some .Rotated, none] := by
  decide +kernel

/-- spec 061 FR9, spec 005 FR13: UAX #53 §2/prose-4 and §5.2/requirement-1: a shadda has a higher class than each vowel, so both normal forms put a damma before it, and the order for display puts it next to the letter. -/
theorem normal_forms_are_not_enough :
    [.nfc, .nfd].map (fun form => reference.normalize form [0x628, 0x651, 0x64F]) = .replicate 2 [0x628, 0x64F, 0x651] ∧ reference.arabicMarkOrder [0x628, 0x651, 0x64F] = [0x628, 0x651, 0x64F] ∧
    [0x64B, 0x64C, 0x64D, 0x64E, 0x64F, 0x650].all (fun vowel => reference.canonicalCombiningClass vowel < reference.canonicalCombiningClass 0x651 && reference.arabicMarkOrder [0x628, vowel, 0x651] == [0x628, 0x651, vowel]) = true := by
  decide +kernel

/-- spec 061 FR9: UAX #53 §heading-29/requirement-1 and §heading-30/prose-1: three marks like a sukun and two maddas have the class 230, where the sukun has 34: each stays behind a vowel, and a small seen behind one of them isn't moved before it, as it is before the sukun. -/
theorem marks_like_a_sukun :
    [0x652, 0x6DF, 0x6E0, 0x6E1, 0x653, 0x6E4].map reference.canonicalCombiningClass = [34, 230, 230, 230, 230, 230] ∧
    [0x6DF, 0x6E0, 0x6E1, 0x653, 0x6E4].all (fun mark => reference.arabicMarkOrder [0x628, 0x64E, mark] == [0x628, 0x64E, mark] && reference.arabicMarkOrder [0x628, mark, 0x6DC] == [0x628, mark, 0x6DC]) = true ∧
    reference.arabicMarkOrder [0x628, 0x652, 0x6DC] = [0x628, 0x6DC, 0x652] := by
  decide +kernel
```
