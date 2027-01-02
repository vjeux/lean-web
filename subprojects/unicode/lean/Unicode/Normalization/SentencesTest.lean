import Unicode.Combination
import Unicode.Normalization.Lengths
import Unicode.Normalization.Pairs
import Unicode.Normalization.Parts
import Unicode.Normalization.Stability

/-!
# What UAX #15 shows, by its sentences

Each example says which sentence of the annex it is of, by the section and the number there, as `marks.txt` has it, and stands beside something that the sentence excludes. What the annex prints otherwise than its own data is in
`docs/spec-issues/uax15-slips.md`, and here is what is so.
-/

namespace Unicode.NormalizationTest

open Database

/-- What the four forms make of a text, in the order NFD, NFC, NFKD, NFKC. -/
private def four (text : List Nat) : List (List Nat) := [Form.nfd, .nfc, .nfkd, .nfkc].map (reference.normalize · text)

/-- Whether two texts are equivalent, canonically and by the compatibility mappings too. -/
private def equivalent (a b : List Nat) : Bool × Bool := (reference.areEquivalent false a b, reference.areEquivalent true a b)

/-! ## §1.1 and §1.2 -/

/-- spec 061 FR2: UAX #15 §1.1/table-1, a row for each subtype, each beside a pair that is not equivalent: another mark, two marks of one class the other way round, another vowel, and the sign of ohm beside a small omega. In the last row the page
has U+03A9 twice; the characters that it is about are U+2126 and that one (`uax15-slips`). [UAX #15: 1.1/requirement-1/3] -/
theorem canonical_examples :
    [([0xC7], [0x43, 0x327]), ([0x71, 0x307, 0x323], [0x71, 0x323, 0x307]), ([0xAC00], [0x1100, 0x1161]), ([0x2126], [0x3A9])].map (fun (a, b) => equivalent a b) =
      .replicate 4 (true, true) ∧
    [([0xC7], [0x43, 0x328]), ([0x71, 0x307, 0x308], [0x71, 0x308, 0x307]), ([0xAC00], [0x1100, 0x1163]), ([0x2126], [0x3C9])].map (fun (a, b) => equivalent a b) =
      .replicate 4 (false, false) := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §1.1/table-2, its sixteen rows: what each is equivalent to by the compatibility mappings, and not canonically. The sign between the digits of a fraction is U+2044, and not the solidus that the page has
(`uax15-slips`). [UAX #15: 1.1/requirement-2/7] -/
theorem weaker_examples :
    let rows : List (List Nat × List Nat) := [([0x210C], [0x48]), ([0x210D], [0x48]), ([0xA0], [0x20]), ([0xFEC9], [0x639]), ([0xFECA], [0x639]), ([0xFECB], [0x639]),
      ([0xFECC], [0x639]), ([0x2460], [0x31]), ([0xFF76], [0x30AB]), ([0xFE37], [0x7B]), ([0xFE38], [0x7D]), ([0x69, 0x2079], [0x69, 0x39]), ([0x69, 0x2089], [0x69, 0x39]),
      ([0x3300], [0x30A2, 0x30D1, 0x30FC, 0x30C8]), ([0xBC], [0x31, 0x2044, 0x34]), ([0x1C6], [0x64, 0x17E])]
    rows.map (fun (a, b) => equivalent a b) = .replicate 16 (false, true) ∧ equivalent [0xBC] [0x31, 0x2F, 0x34] = (false, false) := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §1.2/prose-8 and figure 3: the signs of ångström and of ohm, which no form keeps; the letters that they become stay. [UAX #15: 1.2/prose-8/3; heading-18/prose-3, table-1] -/
theorem singletons_by_figure_3 :
    four [0x212B] = [[0x41, 0x30A], [0xC5], [0x41, 0x30A], [0xC5]] ∧ four [0x2126] = .replicate 4 [0x3A9] ∧ four [0x3A9] = .replicate 4 [0x3A9] ∧
    [0x212B, 0x2126, 0xC5].map reference.isSingleton = [true, true, false] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §1.2/requirement-1 and figure 5: a q with two dots, for which there is no precomposed character: the order of the marks is the same in all forms. Two marks of one class keep theirs. [UAX #15: 1.2/requirement-1/2] -/
theorem marks_by_figure_5 :
    four [0x71, 0x307, 0x323] = .replicate 4 [0x71, 0x323, 0x307] ∧ four [0x71, 0x323, 0x307] = .replicate 4 [0x71, 0x323, 0x307] ∧
    four [0x71, 0x307, 0x308] = .replicate 4 [0x71, 0x307, 0x308] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §1.2/prose-14 and figure 6: the ligature, the superscript five behind a two, and the long s with two dots: what the forms with a K make of them, and the two others don't. [UAX #15: 1.2/prose-14/1, 2] -/
theorem formatting_by_figure_6 :
    four [0xFB01] = [[0xFB01], [0xFB01], [0x66, 0x69], [0x66, 0x69]] ∧ four [0x32, 0x2075] = [[0x32, 0x2075], [0x32, 0x2075], [0x32, 0x35], [0x32, 0x35]] ∧
    four [0x1E9B, 0x323] = [[0x17F, 0x323, 0x307], [0x1E9B, 0x323], [0x73, 0x323, 0x307], [0x1E69]] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §1.2/prose-15 and §1.2/prose-22: no form makes a ligature of the letters of a word, though the three letters and U+FB03 are equivalent by the compatibility mappings. [UAX #15: 1.2/prose-15/1, 2] -/
theorem no_ligature_comes_about :
    four [0x6F, 0x66, 0x66, 0x69, 0x63, 0x65] = .replicate 4 [0x6F, 0x66, 0x66, 0x69, 0x63, 0x65] ∧ equivalent [0xFB03] [0x66, 0x66, 0x69] = (false, true) := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §1.2/prose-20 and §1.2/prose-22, and goal 2.1 of §7, where they are not so (`uax15-slips`): NFC composes a compatibility composite with a mark behind it, so what the text had is gone, and another one is there that it had not.
In NFD both stay. [UAX #15: heading-26/1/item-1] -/
theorem compatibility_composites_in_nfc :
    [0x17F, 0xA8].map reference.isCompatibilityDecomposable = [true, true] ∧ [0x1E9B, 0x385].map reference.isCompatibilityDecomposable = [true, true] ∧
    (reference.normalize .nfc [0x17F, 0x307], reference.normalize .nfc [0xA8, 0x301]) = ([0x1E9B], [0x385]) ∧
    (reference.normalize .nfd [0x17F, 0x307], reference.normalize .nfd [0xA8, 0x301]) = ([0x17F, 0x307], [0xA8, 0x301]) := by
  decide +kernel

/-! ## §1.3 -/

/-- spec 061 FR2: UAX #15 §1.3/requirement-1: a character whose mapping begins with one that has a mapping of its own: U+1E14 is decomposed once to U+0112 and a grave accent, and in full to three. [UAX #15: 1.3/requirement-1/4] -/
theorem decomposed_again :
    reference.mapping? false 0x1E14 = some [0x112, 0x300] ∧ reference.mapping? false 0x112 = some [0x45, 0x304] ∧ reference.decompose false 0x1E14 = [0x45, 0x304, 0x300] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §1.3/prose-8: of the ASCII characters none changes in any form, and of Latin-1 in NFC; the first one after them that is its own NFC and the first that isn't, and an accent of Latin-1 that NFD takes off. -/
theorem first_characters :
    four [0x7F] = .replicate 4 [0x7F] ∧ reference.normalize .nfc [0xFF] = [0xFF] ∧ reference.normalize .nfd [0xE9] = [0x65, 0x301] ∧ reference.normalize .nfc [0x340] = [0x300] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §1.4/prose-3: what is from one offset of a text in NFC to another is in NFC: of <A, ring above, dot below> that is no such text, and of its NFC that is one, U+1EA0 and the ring, each of the four parts. [UAX #15: 1.4/prose-3/2] -/
theorem parts_of_a_text :
    reference.isNormalized .nfc [0x41, 0x30A, 0x323] = false ∧ reference.normalize .nfc [0x41, 0x30A, 0x323] = [0x1EA0, 0x30A] ∧
    [(0, 0), (0, 1), (1, 1), (0, 2)].map (fun (i, n) => reference.isNormalized .nfc (([0x1EA0, 0x30A].drop i).take n)) = .replicate 4 true := by
  decide +kernel

/-- spec 061 FR2, spec 005 FR13: `noPair_compose` refuses a composition that looks only at the character right behind the starter: in U+0041 with a mark below and a ring, the ring could still be composed. -/
theorem wrong_compositions_are_refused :
    let near : List Nat → List Nat
      | a :: b :: rest => match reference.composite? a b with | some p => p :: rest | none => a :: b :: rest
      | text => text
    near [0x41, 0x332, 0x30A] = [0x41, 0x332, 0x30A] ∧ ¬reference.NoPair [0x41, 0x332, 0x30A] ∧ reference.compose [0x41, 0x332, 0x30A] = [0xC5, 0x332] := by
  refine ⟨by decide +kernel, fun h => ?_, by decide +kernel⟩
  have := h [] 0x41 [0x332] 0x30A [] rfl (by decide +kernel) (by decide +kernel)
  exact absurd this (by decide +kernel)

/-! ## §5 -/


/-- spec 061 FR2: UAX #15 §5/prose-2, §5.1/prose-1 and heading-16/prose-2: an exclusion of each of the four kinds, and a letter that is none; and that no form has one of them. U+0958, an exclusion of a script, goes to its two parts. [UAX #15: 5/prose-2/1; 5.1/prose-1/2; heading-18/prose-3; heading-19/prose-3] -/
theorem exclusions_of_four_kinds :
    [0x958, 0x2ADC, 0x2126, 0x344, 0xC5].map (fun c => (reference.isCompositionExclusion c, reference.isSingleton c, reference.isNonStarterDecomposition c, reference.isFullCompositionExclusion c)) =
      [(true, false, false, true), (true, false, false, true), (false, true, false, true), (false, false, true, true), (false, false, false, false)] ∧
    four [0x958] = .replicate 4 [0x915, 0x93C] ∧ four [0x2ADC] = .replicate 4 [0x2ADD, 0x338] ∧ four [0x344] = .replicate 4 [0x308, 0x301] := by
  decide +kernel

/-- Whether a character came with version 3.0 or earlier. -/
private def isEarly : Age → Bool
  | .V1_1 | .V2_0 | .V2_1 | .V3_0 => true
  | _ => false

/-- Where they are: the blocks of the scripts. -/
private def rangesOfScripts : List (Nat × Nat) := [(0x900, 0x80), (0x980, 0x80), (0xA00, 0x80), (0xB00, 0x80), (0xF00, 0x100), (0xFB1D, 0x33)]

/-- The group of an exclusion by its mapping. -/
private def groupOf : List Nat → Option Nat
  | [l, d] =>
    if [0x93C, 0x9BC, 0xA3C, 0xB3C].contains d then some 0 else if [0xFB7, 0xFB5].contains d && reference.script l == .Tibetan then some 1
    else if [0xFB2, 0xFB3].contains l && d == 0xF80 then some 1 else if reference.script l == .Hebrew && reference.script d == .Hebrew then some 2 else none
  | _ => none

/-- spec 061 FR2: UAX #15 §5.1, heading-16/prose-1 to heading-16/prose-6: of all code points, the exclusions that came with version 3.0 or earlier are 67, each of two characters, in three groups: 19 of four scripts of India with their nukta, 14 Tibetan letters with
U+0FB7 or U+0FB5 under another one or two vowel signs of a part above and one below, and 34 Hebrew ones. None was ever added to them, and none can be found by their mappings: U+0931, a letter of Devanagari with the same nukta, is composed. [UAX #15: heading-16/requirement-1, prose-3/1, 2] -/
theorem exclusions_of_scripts :
    (let all := (rangesOfScripts.flatMap fun (first, count) => (List.range count).map (first + ·)).filter fun c => reference.isCompositionExclusion c
     (all.length, all.map fun c => groupOf ((reference.mapping? false c).getD [])) = (67, .replicate 19 (some 0) ++ .replicate 14 (some 1) ++ .replicate 34 (some 2))) ∧
    reference.classesTable.within (Nat.land (Gen.isCompositionExclusionOfClass.bits (Nat.beq · 1)) (Gen.ageOfClass.bits fun n => isEarly (Age.ofNat n))) =
      (rangesOfScripts.flatMap fun (first, count) => (List.range count).map (first + ·)).foldl (fun all c => if reference.isCompositionExclusion c then all + 2 ^ c else all) 0 ∧
    (reference.isCompositionExclusion 0x931, reference.mapping? false 0x931, reference.composite? 0x930 0x93C) = (false, some [0x930, 0x93C], some 0x931) := by
  decide +kernel

/-- spec 061 FR2: UAX #15 heading-17/prose-2 and heading-17/prose-3: of all code points, those that are listed as exclusions and came after version 3.0 are U+2ADC of 3.2 and thirteen musical notes of 3.1. The first is of two characters, of which one came with it
and the other is older; the parts of each note all came with them. [UAX #15: heading-17/prose-2/1, 2, prose-3/1, 2; explains: heading-17/prose-3/3] -/
theorem later_exclusions :
    reference.classesTable.within (Nat.land (Gen.isCompositionExclusionOfClass.bits (Nat.beq · 1)) (Gen.ageOfClass.bits fun n => !isEarly (Age.ofNat n))) =
      2 ^ 0x2ADC + 2 ^ 0x1D15E * (2 ^ 7 - 1) + 2 ^ 0x1D1BB * (2 ^ 6 - 1) ∧
    (reference.age 0x2ADC, reference.mapping? false 0x2ADC, reference.age 0x2ADD, reference.age 0x338) = (.V3_2, some [0x2ADD, 0x338], .V3_2, .V1_1) ∧
    [0x1D15E, 0x1D15F, 0x1D160, 0x1D161, 0x1D162, 0x1D163, 0x1D164, 0x1D1BB, 0x1D1BC, 0x1D1BD, 0x1D1BE, 0x1D1BF, 0x1D1C0].all (fun c =>
      reference.isCompositionExclusion c && reference.age c == .V3_1 && ((reference.mapping? false c).getD []).all (reference.age · == .V3_1)) = true := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §3/requirement-1, the fourth and the fifth sentence, and heading-17/prose-1: 3.1 is the composition version: each primary composite that came later has a part that came with it or still later, so no text that an older version has is
composed by it. U+1B06 of 5.0 is one, and U+1B35, its second part, came with it. [UAX #15: 3/requirement-1/4, 5; heading-17/requirement-2/1] -/
theorem later_composites :
    (reference.composites.toList.all fun (s, p) => isEarly (reference.age p) || reference.age p == .V3_1 || s.any fun c => reference.age c == reference.age p) = true ∧
    (reference.composite? 0x1B05 0x1B35, reference.age 0x1B06, reference.age 0x1B35) = (some 0x1B06, .V5_0, .V5_0) ∧
    (reference.composites.toList.any fun (_, p) => !isEarly (reference.age p)) = true := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §14.1.3/prose-1, the first sentence: no class is above 254, for any code point, in either version. -/
theorem classes_are_below_255 : Gen.canonicalCombiningClassOfClass.bits (Nat.blt 254 ·) = 0 ∧ Gen.canonicalCombiningClassOfClass.bits (Nat.beq 240 ·) ≠ 0 := by decide +kernel

/-! ## §6 -/

/-- spec 061 FR2: UAX #15 heading-23/prose-1, where it is not so (`uax15-slips`): only the forms that compose keep a Hangul syllable, as the last row of both tables has it. [UAX #15: heading-23/prose-1/4] -/
theorem syllables_are_decomposed : four [0xAC03] = [[0x1100, 0x1161, 0x11AA], [0xAC03], [0x1100, 0x1161, 0x11AA], [0xAC03]] := by decide +kernel

/-! ## §7 -/

/-- spec 061 FR2: UAX #15 heading-26/1, goal 2.2, where it is not so (`uax15-slips`): U+09C7 and U+09BE are marks, but conjoining jamo are none, no class is above 0 and nothing of it is excluded from composition, and NFC changes the text. [UAX #15: heading-26/1/item-2/1, 2] -/
theorem jamo_are_no_marks :
    [0x1100, 0x1161].map (fun c => (reference.isCombining c, reference.isStarter c, reference.isFullCompositionExclusion c)) = .replicate 2 (false, true, false) ∧
    reference.normalize .nfc [0x1100, 0x1161] = [0xAC00] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 heading-26/1, goal 2.3: a horn between a D and a dot below doesn't keep the two apart (example f of table 6), and a dot above, of the class that the next mark has, does. [UAX #15: heading-26/1/item-3/1] -/
theorem irrelevant_marks :
    reference.normalize .nfc [0x44, 0x31B, 0x323] = [0x1E0C, 0x31B] ∧ reference.normalize .nfc [0x61, 0x308, 0x301] = [0xE4, 0x301] ∧
    reference.normalize .nfc [0x45, 0x308, 0x300] = [0xCB, 0x300] := by
  decide +kernel

/-! ## §9 -/

/-- spec 061 FR2: UAX #15 §9/prose-6: U+0338 has Maybe for NFC, and the characters from U+F900 to U+FA0D have No; the letter A isn't listed and has Yes. The sample of the file before it prints another property beside those letters (`uax15-slips`). [UAX #15: 9/prose-6/1, 3] -/
theorem values_of_the_sample :
    (reference.quickCheckOf .nfc 0x338, reference.quickCheckOf .nfc 0x41) = (.Maybe, .Yes) ∧ ((List.range 270).all fun i => reference.quickCheckOf .nfc (0xF900 + i) == .No) = true ∧
    reference.quickCheckOf .nfc 0xFA0E = .Yes := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §9/prose-8: NFC does reach three times: with U+FB2C in UTF-16 and UTF-32, and with U+1D160 in UTF-8. The sentence is about NFC only: NFD makes four characters of U+1F82, which NFC keeps, and NFKC eighteen of U+FDFA. [UAX #15: 9/prose-8/2] -/
theorem lengths_by_the_form :
    (reference.normalize .nfc [0xFB2C], EncodingForm.utf16.length (reference.normalize .nfc [0xFB2C]), EncodingForm.utf16.length [0xFB2C]) = ([0x5E9, 0x5BC, 0x5C1], 3, 1) ∧
    (EncodingForm.utf8.length (reference.normalize .nfc [0x1D160]), EncodingForm.utf8.length [0x1D160]) = (12, 4) ∧
    (EncodingForm.utf32.length (reference.normalize .nfd [0x1F82]), EncodingForm.utf32.length (reference.normalize .nfc [0x1F82])) = (4, 1) ∧
    EncodingForm.utf32.length (reference.normalize .nfkc [0xFDFA]) = 18 ∧
    [0x7F, 0x80, 0x7FF, 0x800, 0xFFFF, 0x10000].map (fun c => (EncodingForm.utf8.units c, EncodingForm.utf16.units c)) = [(1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2)] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §9.1/prose-9: an a with a breve is its own NFC, and with an ogonek behind it becomes an a with an ogonek, and a breve. It composes with four marks behind it, too, so it misses the fourth condition as well as the fifth
(`uax15-slips`). [UAX #15: 9.1/prose-9/2, 3; explains: 9.1/prose-9/1] -/
theorem breve_is_not_stable :
    (reference.normalize .nfc [0x103] = [0x103] ∧ reference.normalize .nfc [0x103, 0x328] = [0x105, 0x306] ∧
      [0x300, 0x301, 0x309, 0x303].map (reference.composite? 0x103) = [some 0x1EB1, some 0x1EAF, some 0x1EB3, some 0x1EB5]) ∧ ¬reference.IsStable .nfc 0x103 := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  exact absurd (h.before rfl 0x328) (by decide +kernel)

/-- spec 061 FR2, spec 005 FR13: UAX #15 §9.1/prose-9, the last sentence: an a with an ogonek is stable in NFC, whatever character stands before it or behind it. So `concatenateAt_eq` is about something. [UAX #15: 9.1/prose-9/4] -/
theorem ogonek_is_stable : reference.IsStable .nfc 0x105 := by
  have hr : reference ∈ editions := by simp [editions, reference]
  refine isStable_of_pair hr (l := 0x61) (d := 0x328) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (composite?_none_of_table hr (by decide) (by decide +kernel)) fun x hx => ?_
  cases hp : reference.composite? 0x61 x with
  | none => rfl
  | some p =>
    exfalso
    rcases composite?_cases hr hp with hm | ⟨_, hm⟩
    · obtain ⟨i, _, _, ⟨_, e⟩ | ⟨_, e⟩⟩ := Hangul.mapping?_iff.1 hm <;> have := (List.cons.inj e).1 <;> omega
    · have hall : (reference.composites.toList.all fun (s, _) => match s with | [0x61, d] => !reference.isReorderable 0x328 d | _ => true) = true := by decide +kernel
      have := List.all_eq_true.1 hall _ hm
      simp [hx] at this

/-- spec 061 FR2, spec 005 FR13: UAX #15 §9.1/prose-11: an a with a breve fulfills three of the five conditions of a stable code point and not the others, and so do the two properties for it; two texts are parted at a comma, and the a with the breve is
normalized again. [UAX #15: 9.1/prose-11/1] -/
theorem boundaries_need_not_be_stable :
    reference.isBoundary .nfc 0x103 = true ∧ ¬reference.IsStable .nfc 0x103 ∧
    reference.concatenateAt .nfc (· == 0x2C) [0x103, 0x2C, 0x61] [0x302, 0x2C, 0x103] = [0x103, 0x2C, 0xE2, 0x2C, 0x103] := by
  exact ⟨by decide +kernel, breve_is_not_stable.2, by decide +kernel⟩

/-- spec 061 FR2: UAX #15 §9.2/table-1 and §9.2/requirement-1, with the vowel signs AA, A and E of Kirat Rai: U+16D68 is a composite of U+16D67 and itself and is its own NFC, with Maybe; U+16D69 is one of U+16D63 and U+16D67, and U+16D6A one of U+16D69 and
U+16D67. A composition that stops at the two last characters would give <16D63, 16D68>. [UAX #15: 9.2/requirement-1/1 to 4, requirement-2/2] -/
theorem composites_that_change :
    [0x16D63, 0x16D67, 0x16D68, 0x16D69, 0x16D6A].map (fun c => ((reference.mapping? false c).getD [c], reference.normalize .nfd [c], reference.normalize .nfc [c])) =
      [([0x16D63], [0x16D63], [0x16D63]), ([0x16D67], [0x16D67], [0x16D67]), ([0x16D67, 0x16D67], [0x16D67, 0x16D67], [0x16D68]),
        ([0x16D63, 0x16D67], [0x16D63, 0x16D67], [0x16D69]), ([0x16D69, 0x16D67], [0x16D63, 0x16D67, 0x16D67], [0x16D6A])] ∧
    [[0x16D63, 0x16D68], [0x16D67, 0x16D68], [0x16D63, 0x16D67, 0x16D68], [0x16D69, 0x16D68]].map (fun t => (reference.normalize .nfd t, reference.normalize .nfc t)) =
      [([0x16D63, 0x16D67, 0x16D67], [0x16D6A]), ([0x16D67, 0x16D67, 0x16D67], [0x16D68, 0x16D67]), ([0x16D63, 0x16D67, 0x16D67, 0x16D67], [0x16D6A, 0x16D67]),
        ([0x16D63, 0x16D67, 0x16D67, 0x16D67], [0x16D6A, 0x16D67])] ∧
    reference.normalize .nfc [0x16D63, 0x16D67, 0x16D67] = [0x16D6A] ∧ [0x16D68, 0x16D69].map (reference.quickCheckOf .nfc) = [.Maybe, .Yes] := by
  decide +kernel

/-! ## §10 -/

/-- spec 061 FR2, spec 005 FR13: UAX #15 §10/prose-17, where it is not so (`uax15-slips`): a process that preserves NFC and doesn't respect canonical equivalence, for it looks at texts in no form as well: it gives an a for the sign of ångström, and leaves every
text that is in NFC. [UAX #15: 10/prose-17/3] -/
theorem preserving_is_not_respecting :
    reference.Preserves .nfc (fun text => if text = [0x212B] then [0x61] else text) ∧
    ¬reference.Respects (fun a b => reference.areEquivalent false a b = true) (fun text => if text = [0x212B] then [0x61] else text) := by
  refine ⟨fun text ht => ?_, fun h => ?_⟩
  · dsimp only
    split
    · next he => subst he; exact absurd ht (by decide +kernel)
    · exact ht
  · have := h [0x212B] [0xC5] (by decide +kernel)
    exact absurd this (by decide +kernel)

/-- spec 061 FR2: UAX #15 §10/1/item-7: there is something that does as `takes_one_text` wants it, and takes a text without a mark and an equivalent one with it. -/
theorem marked_texts :
    let take (text : List Nat) (isMarked : Bool) := if isMarked && !reference.isNormalized .nfc text then none else some (reference.normalize .nfc text)
    (take [0x41, 0x30A] true, take [0x41, 0x30A] false, take [0xC5] true) = (none, some [0xC5], some [0xC5]) := by
  decide +kernel

/-- spec 061 FR2, spec 005 FR13: UAX #15 §10/prose-17, the other way round: a process that respects canonical equivalence and doesn't preserve NFC: NFD itself. [UAX #15: 10/prose-17/3] -/
theorem respecting_is_not_preserving : reference.Respects (fun a b => reference.areEquivalent false a b = true) (reference.normalize .nfd) ∧ ¬reference.Preserves .nfc (reference.normalize .nfd) :=
  ⟨fun a b he => by rw [respects_normalize (by simp [editions, reference]) .nfd a b he]; exact beq_self_eq_true _, fun h => absurd (h [0xC5] (by decide +kernel)) (by decide +kernel)⟩

/-- spec 061 FR2: UAX #15 §10/requirement-2 and §10/requirement-4: a process that decomposes gives one text for both of two equivalent ones, and one that leaves them gives two that are equivalent, which is enough. The set of the categories in a text is
another one for each of them, and that is as it should be. -/
theorem outputs_may_differ :
    let (a, b) := ([0x212B, 0x3B], [0x41, 0x30A, 0x37E])
    reference.areEquivalent false a b = true ∧ a ≠ b ∧ reference.normalize .nfd a = reference.normalize .nfd b ∧
    (a.map reference.generalCategory, b.map reference.generalCategory) = ([.Lu, .Po], [.Lu, .Mn, .Po]) := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §10/prose-14: what a process that respects canonical equivalence says at the offset 1 of <A-ring, semicolon>, it says at the offset 2 of <A, ring, semicolon>; at 1 in the second text it is free. -/
theorem word_breaks_of_equivalent_texts {isWordBreak : List Nat → Nat → Bool} (h : reference.RespectsAt isWordBreak) :
    isWordBreak [0xC5, 0x3B] 1 = isWordBreak [0x41, 0x30A, 0x3B] 2 ∧ reference.areOffsetsEquivalent [0xC5, 0x3B] 1 [0x41, 0x30A, 0x3B] 1 = false :=
  ⟨h _ _ _ _ (by decide +kernel), by decide +kernel⟩

/-- spec 061 FR2: UAX #15 §10/prose-16: and the next one behind the beginning is at 1 in the first text if and only if it is at 2 in the second. -/
theorem next_word_breaks_of_equivalent_texts {nextWordBreak : List Nat → Nat → Nat} (h : reference.RespectsTo nextWordBreak) :
    nextWordBreak [0xC5, 0x3B] 0 = 1 ↔ nextWordBreak [0x41, 0x30A, 0x3B] 0 = 2 := by
  have h := h [0xC5, 0x3B] 0 [0x41, 0x30A, 0x3B] 0 (by decide +kernel)
  generalize nextWordBreak [0xC5, 0x3B] 0 = p at h ⊢
  generalize nextWordBreak [0x41, 0x30A, 0x3B] 0 = q at h ⊢
  have hp : p = 0 ∨ p = 1 ∨ (List.take p [0xC5, 0x3B] = [0xC5, 0x3B] ∧ List.drop p [0xC5, 0x3B] = []) := by
    match p with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | p + 2 => exact .inr (.inr ⟨by simp, by simp⟩)
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ (List.take q [0x41, 0x30A, 0x3B] = [0x41, 0x30A, 0x3B] ∧ List.drop q [0x41, 0x30A, 0x3B] = []) := by
    match q with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | 2 => exact .inr (.inr (.inl rfl))
    | q + 3 => exact .inr (.inr (.inr ⟨by simp, by simp⟩))
  constructor
  · rintro rfl
    rcases hq with rfl | rfl | rfl | ⟨h1, h2⟩
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
    · rfl
    · rw [areOffsetsEquivalent, h1, h2] at h; exact absurd h (by decide +kernel)
  · rintro rfl
    rcases hp with rfl | rfl | ⟨h1, h2⟩
    · exact absurd h (by decide +kernel)
    · rfl
    · rw [areOffsetsEquivalent, h1, h2] at h; exact absurd h (by decide +kernel)

/-! ## §11.5 -/

/-- What table 10 has in its rows but for Hangul: the first characters with the last ones. -/
private def rowsOfTable10 : List (Nat × List Nat) := [(0x9C7, [0x9BE, 0x9D7]), (0xB47, [0xB3E, 0xB56, 0xB57]), (0xBC6, [0xBBE, 0xBD7]), (0xBC7, [0xBBE]), (0xB92, [0xBD7]), (0xCC6, [0xCC2, 0xCD5, 0xCD6]), (0xCBF, [0xCD5]),
  (0xCCA, [0xCD5]), (0xD47, [0xD3E]), (0xD46, [0xD3E, 0xD57]), (0x1025, [0x102E]), (0xDD9, [0xDCF, 0xDDF])]

/-- Whether a character came after version 4.0, in which the sequences of the table still mattered. -/
private def isLater (c : Nat) : Bool := match reference.age c with
  | .V1_1 | .V2_0 | .V2_1 | .V3_0 | .V3_1 | .V3_2 | .V4_0 => false
  | _ => true

/-- spec 061 FR2: UAX #15 §11.5/table-1: its rows are the pairs of starters with a primary composite, of the characters that were there before 4.1: those of the table, and with the jamo and syllables of its last two rows those of Hangul. With an acute
accent between the two, what the words of 3.2 gave puts the composite before the accent. [UAX #15: 11.5/requirement-1/3] -/
theorem sequences_of_table_10 :
    ((reference.composites.toList.filter fun (s, p) => s.all reference.isStarter && !isLater p).map (·.1)).all (fun s => match s with
      | [l, d] => (rowsOfTable10.lookup l).any (·.contains d)
      | _ => false) = true ∧
    (rowsOfTable10.all fun (l, ds) => ds.all fun d => match reference.composite? l d with
      | some p => reference.normalizeAsIn (3, 2) .nfc [l, 0x301, d] (isByLetter := true) == [p, 0x301] && reference.normalizeAsIn (4, 1) .nfc [l, 0x301, d] (isByLetter := true) == [l, 0x301, d]
      | none => false) = true ∧
    ((List.range 19).all fun l => (List.range 21).all fun v => reference.composite? (0x1100 + l) (0x1161 + v) == some (0xAC00 + 588 * l + 28 * v)) = true ∧
    [(0x1113, 0x1161), (0x1100, 0x1176), (0xAC00, 0x11A7), (0xAC00, 0x11C3), (0xAC01, 0x11A8)].map (fun (a, b) => reference.composite? a b) = .replicate 5 none := by
  decide +kernel

end Unicode.NormalizationTest
