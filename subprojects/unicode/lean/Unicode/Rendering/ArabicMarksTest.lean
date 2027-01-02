import Unicode.Rendering.ArabicMarks

/-!
# What UAX #53 shows, by its sentences

The annex says in words what its figures show, and that is what is here; the figures themselves are pictures. The letter is U+0628 where a sentence names none.
-/

namespace Unicode.ArabicMarksTest

open Database

/-- spec 061 FR9: UAX #53 §2/table-1, its twelve rows: the classes, with every code point that has one from 27 to 35. U+08D9, a mark below, has the class of those above by mistake (§5.8/requirement-1). [UAX #53: heading-31/requirement-1/1; 5.8/requirement-1/1, 3; explains: 5.8/requirement-1/2] -/
theorem classes_by_table_1 :
    [0x34F, 0x10EFC, 0x655, 0x6ED, 0x654, 0x6E2, 0x8D9].map reference.canonicalCombiningClass = [0, 0, 220, 220, 230, 230, 230] ∧
    [(27, [0x64B, 0x8F0]), (28, [0x64C, 0x8F1]), (29, [0x64D, 0x8F2]), (30, [0x618, 0x64E]), (31, [0x619, 0x64F]), (32, [0x61A, 0x650]), (33, [0x651]), (34, [0x652]), (35, [0x670])].all
      (fun (ccc, points) => reference.classesTable.within (Gen.canonicalCombiningClassOfClass.bits (Nat.beq · ccc)) == points.foldl (fun all c => all + 2 ^ c) 0) = true := by
  decide +kernel

/-- spec 061 FR9: UAX #53 §3.1/prose-1 and §4.3: of all code points, the marks that belong to their letter: the eight of the sections of §4.3, those of Uyghur, and the three that 18.0.0 brought, of which 17.0.0 has none. U+0653, U+06E4, U+10EFC and the marks like a sukun are
none (§5.4). [UAX #53: heading-23/prose-1/1; heading-30/prose-1; heading-31/requirement-1/1] -/
theorem modifier_marks :
    reference.classesTable.within (Gen.isModifierCombiningMarkOfClass.bits (Nat.beq · 1)) =
      [0x654, 0x655, 0x658, 0x6DC, 0x6E3, 0x6E7, 0x6E8, 0x8CA, 0x8CB, 0x8CD, 0x8CE, 0x8CF, 0x8D3, 0x8F3, 0x10EF4, 0x10EF6, 0x10EF9].foldl (fun all c => all + 2 ^ c) 0 ∧
    [0x10EF4, 0x10EF6, 0x10EF9].map v17_0_0.isModifierCombiningMark = [false, false, false] ∧
    [0x653, 0x6E4, 0x6DF, 0x6E0, 0x6E1, 0x10EFC].map reference.isModifierCombiningMark = .replicate 6 false := by
  decide +kernel

/-- spec 061 FR9: UAX #53 §3.2/1/item-3 to §3.2/1/item-5, all steps in one row: a kasra, a fatha, a shadda, a meem above, a hamza above, a hamza below and a low meem, in canonical order and in the order for display: the hamza below, the shadda, and then the vowels. The hamza above is
not moved, for the meem before it is no mark of a letter. Two that begin the marks above do go, both, and so do two below. -/
theorem all_steps :
    reference.normalize .nfd [0x628, 0x650, 0x64E, 0x651, 0x6E2, 0x654, 0x655, 0x6ED] = [0x628, 0x64E, 0x650, 0x651, 0x655, 0x6ED, 0x6E2, 0x654] ∧
    reference.arabicMarkOrder [0x628, 0x650, 0x64E, 0x651, 0x6E2, 0x654, 0x655, 0x6ED] = [0x628, 0x655, 0x651, 0x64E, 0x650, 0x6ED, 0x6E2, 0x654] ∧
    reference.arabicMarkOrder [0x628, 0x8CF, 0x8D3, 0x6ED, 0x655, 0x6DC, 0x6E7, 0x6E1, 0x654, 0x651, 0x651, 0x64B] =
      [0x628, 0x8CF, 0x8D3, 0x6DC, 0x6E7, 0x651, 0x651, 0x64B, 0x6ED, 0x655, 0x6E1, 0x654] := by
  decide +kernel

/-- spec 061 FR9: UAX #53 §4.3, what each of its sections says in words of the order that comes of two marks, the one nearer to the letter first: in the order of the text, a damma and a hamza above (heading-15/prose-3), a kasra and a hamza below (heading-15/prose-4), a
sukun and a small seen above (heading-17/requirement-2), a shadda and a small yeh (heading-18/prose-2), a sukun and a small noon (heading-20/requirement-1), a damma and a small noon (heading-20/prose-3), a fatha and a large dot above (heading-21/requirement-1), a kasra and a small noon
with a fatha and one with a damma (heading-22/requirement-1, heading-22/requirement-2). In canonical order each of them is the other way round. [UAX #53: 4.2/prose-1/2; heading-15/requirement-1, requirement-2; heading-17/requirement-2/1 to 3; heading-18/requirement-1; heading-20/requirement-1/1 to 3, prose-3/3, prose-4; heading-21/requirement-1/1 to 3; heading-22/requirement-1/1 to 3, requirement-2/1 to 3; explains: 4.2/prose-1/3; heading-20/prose-3/1, 2] -/
theorem examples_of_section_4_3 :
    let pairs := [(0x64F, 0x654), (0x650, 0x655), (0x652, 0x6DC), (0x651, 0x6E7), (0x652, 0x6E8), (0x64F, 0x6E8), (0x64E, 0x8CE), (0x650, 0x10EF4), (0x650, 0x10EF6)]
    (pairs.all fun (a, b) => reference.arabicMarkOrder [0x628, a, b] == [0x628, b, a] && reference.normalize .nfd [0x628, a, b] == [0x628, a, b]) = true ∧
    -- With a joiner between them they stay as they are (§4.2/prose-1, and the last sentence of each section).
    (pairs.all fun (a, b) => reference.arabicMarkOrder [0x628, a, 0x34F, b] == [0x628, a, 0x34F, b]) = true := by
  decide +kernel

/-- spec 061 FR9: UAX #53, the texts that the algorithm doesn't change: marks that stand as they are to be drawn (heading-17/prose-5, heading-18/prose-3): a small seen before a sukun, a small yeh before a shadda. U+10EFC, with class 0, parts the marks before it from those behind it
(heading-31/requirement-1). [UAX #53: heading-31/requirement-1/2] -/
theorem unchanged_texts :
    [[0x635, 0x6DC, 0x652], [0x628, 0x6E7, 0x651], [0x644, 0x64E, 0x10EFC, 0x653]].all (fun text => reference.arabicMarkOrder text == text) = true := by
  decide +kernel

/-- spec 061 FR9: UAX #53 heading-23/prose-1: a crown stands under a fatha, and a hamza that is there too under the crown. [UAX #53: heading-23/prose-1/2] -/
theorem crowns :
    reference.arabicMarkOrder [0x648, 0x64E, 0x10EF9] = [0x648, 0x10EF9, 0x64E] ∧ reference.arabicMarkOrder [0x627, 0x654, 0x64E, 0x10EF9] = [0x627, 0x654, 0x10EF9, 0x64E] ∧
    reference.arabicMarkOrder [0x623, 0x64E, 0x10EF9] = [0x627, 0x654, 0x10EF9, 0x64E] := by
  decide +kernel

/-- spec 061 FR9, spec 005 FR13: UAX #53 §5.1/prose-1: an alef above and a madda come in one order behind every letter. From NFC they would not: it makes one character of an alef and a madda, and leaves the lam. [UAX #53: 5.1/prose-1/1, 2] -/
theorem decomposed_and_not_composed :
    (reference.arabicMarkOrder [0x627, 0x670, 0x653], reference.arabicMarkOrder [0x644, 0x670, 0x653]) = ([0x627, 0x670, 0x653], [0x644, 0x670, 0x653]) ∧
    (reference.arabicOrderAfter [] (reference.normalize .nfc [0x627, 0x670, 0x653]), reference.arabicOrderAfter [] (reference.normalize .nfc [0x644, 0x670, 0x653])) = ([0x622, 0x670], [0x644, 0x670, 0x653]) := by
  decide +kernel

/-- spec 061 FR9, spec 005 FR13: UAX #53 §2/prose-4 and §5.2/requirement-1: a shadda has a higher class than each vowel, so both normal forms put a damma before it, and the order for display puts it next to the letter. [UAX #53: 2/prose-4/1, 2; 5.2/requirement-1] -/
theorem normal_forms_are_not_enough :
    [.nfc, .nfd].map (fun form => reference.normalize form [0x628, 0x651, 0x64F]) = .replicate 2 [0x628, 0x64F, 0x651] ∧ reference.arabicMarkOrder [0x628, 0x651, 0x64F] = [0x628, 0x651, 0x64F] ∧
    [0x64B, 0x64C, 0x64D, 0x64E, 0x64F, 0x650].all (fun vowel => reference.canonicalCombiningClass vowel < reference.canonicalCombiningClass 0x651 && reference.arabicMarkOrder [0x628, vowel, 0x651] == [0x628, 0x651, vowel]) = true := by
  decide +kernel

/-- spec 061 FR9: UAX #53 §heading-29/requirement-1 and §heading-30/prose-1: three marks like a sukun and two maddas have the class 230, where the sukun has 34: each stays behind a vowel, and a small seen behind one of them isn't moved before it, as it is before the sukun. [UAX #53: heading-29/requirement-1/1 to 3, 5; heading-30/prose-1; explains: heading-29/requirement-1/4] -/
theorem marks_like_a_sukun :
    [0x652, 0x6DF, 0x6E0, 0x6E1, 0x653, 0x6E4].map reference.canonicalCombiningClass = [34, 230, 230, 230, 230, 230] ∧
    [0x6DF, 0x6E0, 0x6E1, 0x653, 0x6E4].all (fun mark => reference.arabicMarkOrder [0x628, 0x64E, mark] == [0x628, 0x64E, mark] && reference.arabicMarkOrder [0x628, mark, 0x6DC] == [0x628, mark, 0x6DC]) = true ∧
    reference.arabicMarkOrder [0x628, 0x652, 0x6DC] = [0x628, 0x6DC, 0x652] := by
  decide +kernel

/-- spec 061 FR9: UAX #53 §5.8/prose-2: with U+08D9, which has the class of the marks above, every mark below comes nearer to the letter, and a joiner prevents it. [UAX #53: 5.8/prose-2/1, 2] -/
theorem noon_with_kasra :
    reference.arabicMarkOrder [0x628, 0x8D9, 0x6ED] = [0x628, 0x6ED, 0x8D9] ∧ reference.arabicMarkOrder [0x630, 0x8D9, 0x34F, 0x6ED] = [0x630, 0x8D9, 0x34F, 0x6ED] := by
  decide +kernel

/-- spec 061 FR9, spec 005 FR13: `areEquivalent_arabicMarkOrder` refuses an order that moves a mark past another one of its class: the two are not equivalent, and the annex moves only marks that begin those of their class for that reason (§3.2/1/item-4). -/
theorem wrong_orders_are_refused :
    reference.areEquivalent false [0x628, 0x654, 0x6E2] [0x628, 0x6E2, 0x654] = false ∧ reference.arabicMarkOrder [0x628, 0x6E2, 0x654] = [0x628, 0x6E2, 0x654] := by
  decide +kernel

end Unicode.ArabicMarksTest
