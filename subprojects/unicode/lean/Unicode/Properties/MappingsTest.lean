import Unicode.Casing.Mappings
import Unicode.Normalization.Data
import Unicode.Properties.PointSets

/-!
# Decompositions and mappings of case, by UAX #44 §5.3, §5.6 and §5.7.3

What the annex says of the mappings in the files, for every character that has one.
-/

namespace Unicode.MappingsTest

open Database PointSets

/-! ## Decompositions (§5.7.3) -/

/-- spec 061 FR2: UAX #44 §5.7.3/requirement-2 and §5.7.3/requirement-1: a canonical mapping has one or two characters, and the second one has no mapping. U+2126 has one of a single character, and U+1E14 one whose first character has one of its own. [UAX #44: 5.7.3/requirement-1/1, 2, requirement-2/1, 2] -/
theorem canonical_mappings_are_short :
    (reference.decompositionMappingTable.check fun c n => match Nat.blt n 0x200000, reference.decompositionType c with
      | true, _ => true
      | false, .Canonical => match textOf n with | [_, d] => reference.isAlone d | _ => false
      | false, _ => true) = true ∧
    (reference.mapping? false 0x2126, reference.mapping? false 0x1E14, (reference.mapping? false 0x112).isSome) = (some [0x3A9], some [0x112, 0x300], true) := by
  decide +kernel

/-- spec 061 FR2: UAX #44 §5.7.3/requirement-2 of the syllables, whose mappings are arithmetic: the second character has none. [UAX #44: 5.7.3/requirement-2/1, 2] -/
theorem mappings_of_syllables_are_short {s : Nat} {text : List Nat} (h : Hangul.mapping? s = some text) : ∃ a b, text = [a, b] ∧ Hangul.mapping? b = none := by
  obtain ⟨i, _, hi, h⟩ := Hangul.mapping?_iff.1 h
  have none_of {b : Nat} (hb : b < 0xAC00) : Hangul.mapping? b = none := by
    cases hm : Hangul.mapping? b with
    | none => rfl
    | some _ => obtain ⟨j, hj, _⟩ := Hangul.mapping?_iff.1 hm; omega
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨_, _, rfl, none_of (by omega)⟩
  · exact ⟨_, _, rfl, none_of (by omega)⟩

/-- spec 061 FR2: UAX #44 §5.4/prose-4: a character whose type is Canonical has a canonical mapping, and no other has one; what has another type has a mapping that only compatibility uses; what has none is not in the table. [UAX #44: 5.4/prose-4/1 to 3; explains: 5.4/prose-4/4, 5] -/
theorem decomposition_types :
    (let syllables := having Gen.hangulSyllableTypeOfClass fun n => [HangulSyllableType.LV_Syllable, .LVT_Syllable].contains (.ofNat n)
     having Gen.decompositionTypeOfClass (fun n => DecompositionType.ofNat n != .None) = Nat.lor reference.decompositionMappingTable.used syllables ∧ less syllables (having Gen.decompositionTypeOfClass fun n => DecompositionType.ofNat n == .Canonical) = 0) ∧
    [0xC0, 0xA0, 0xAC00, 0x41].map (fun c => (reference.decompositionType c, (reference.mapping? false c).isSome, (reference.mapping? true c).isSome)) =
      [(.Canonical, true, true), (.Nobreak, false, true), (.Canonical, true, true), (.None, false, false)] := by
  decide +kernel

/-- And the type says which mappings are applied, of any character that has one in the table: a canonical one always, and every other one only for compatibility. [UAX #44: 5.4/prose-4/1 to 3] -/
theorem mapping_by_its_type (db : Database) {c : Nat} {text : List Nat} (hc : Hangul.mapping? c = none) (h : db.decompositionMappingTable.sequence Gen.sequences c = some text) (ht : db.decompositionType c ≠ .None) :
    db.mapping? true c = some text ∧ (db.mapping? false c = some text ↔ db.decompositionType c = .Canonical) := by
  unfold mapping?
  rw [hc, h]
  cases hd : db.decompositionType c <;> simp_all [DecompositionType.isApplied]

/-- spec 061 FR2: UAX #44 §5.7.3/prose-3: no mapping has more than 18 characters, and one has as many, that of U+FDFA. [UAX #44: 5.7.3/prose-3/1 to 3] -/
theorem longest_mapping :
    -- How long a mapping is stands in the lowest five bits of its number, as `Table.sequence` reads it.
    (reference.decompositionMappingTable.check fun c n => Nat.blt n 0x200000 || (match Nat.mod (Nat.sub n 0x200000) 32 with | 18 => c == 0xFDFA | length => Nat.blt length 18)) = true ∧ ((reference.mapping? true 0xFDFA).getD []).length = 18 := by
  decide +kernel

/-- spec 061 FR2: UAX #44 §5.7.3/requirement-3: what a character is decomposed to is in canonical order by itself: these, of which one has three marks and one is a syllable; of every character the suite `unicode/database` asks it (`kinds`). What a text is decomposed to need not be. [UAX #44: 5.7.3/requirement-3/1, 2] -/
theorem full_decompositions_are_ordered :
    [0x1F82, 0xFB2C, 0x1EAD, 0xAC01, 0xFDFA].all (fun c => [true, false].all fun k => reference.order (reference.decompose k c) == reference.decompose k c) = true ∧ reference.decompose false 0x1F82 = [0x3B1, 0x313, 0x300, 0x345] ∧
    [0xE9, 0x323].flatMap (reference.decompose false) = [0x65, 0x301, 0x323] ∧ reference.normalize .nfd [0xE9, 0x323] = [0x65, 0x323, 0x301] := by
  decide +kernel

/-- spec 061 FR2: UAX #44 §5.7.3/prose-9 and §5.7.3/prose-10: U+CE31 has a mapping to two characters, and is decomposed to three. [UAX #44: 5.7.3/prose-9/3, prose-10/2; explains: 5.7.3/prose-9/1; Unicode Standard: 3.12.2/prose-10] -/
theorem mapping_of_a_syllable :
    (reference.mapping? false 0xCE31, reference.decompositionMapping 0xCE31, reference.decompose false 0xCE31, reference.hangulSyllableType 0xCE31) = (some [0xCE20, 0x11B8], [0xCE20, 0x11B8], [0x110E, 0x1173, 0x11B8], .LVT_Syllable) := by
  decide +kernel

/-! ## Case (§5.6) -/

/-- Whether a text of one character is changed by lower case, upper case, title case and folding, as D139 to D142 say it: its NFD is what is mapped. -/
private def changesOf (c : Nat) : List Bool := [!reference.isLowercaseText [c], !reference.isUppercaseText [c], !reference.isTitlecaseText (fun t => [t]) [c], !reference.isCasefoldedText [c]]

private def changesSaid (c : Nat) : List Bool := [reference.isChangesWhenLowercased c, reference.isChangesWhenUppercased c, reference.isChangesWhenTitlecased c, reference.isChangesWhenCasefolded c]

/-- spec 061 FR1, FR8: UAX #44 §5.3/table-1, the four rows about changes of case: the NFD of a character changes by a mapping when the property says so: a capital, a small letter, one in title case, U+00DF, U+1E9E, a digit, and U+0345, which changes in upper case though it has none. The suite `unicode/database` asks it of every character (`kinds`). [Unicode
Standard: 3.13.4/prose-6, prose-9, prose-12, prose-15; UAX #44: 5.3/table-1; Unicode Standard: 3.13.4/prose-6, prose-9, prose-12, prose-15] -/
theorem changes_of_case :
    [0x41, 0x61, 0x1C5, 0xDF, 0x1E9E, 0x31, 0x345].map changesOf = [[true, false, false, true], [false, true, true, false], [true, true, false, true], [false, true, true, true], [true, false, false, true], [false, false, false, false], [false, true, true, true]] ∧
    [0x41, 0x61, 0x1C5, 0xDF, 0x1E9E, 0x31, 0x345].map changesSaid = [0x41, 0x61, 0x1C5, 0xDF, 0x1E9E, 0x31, 0x345].map changesOf := by
  decide +kernel

/-- spec 061 FR1, FR8: UAX #44 §5.3/table-1: what has one of the properties has a mapping or a decomposition, and every other code point has none of them. They are about the NFD: that of U+00C5 begins with a capital, and that of U+1F80 has three characters, of which two change in upper case. [UAX #44: 5.3/table-1; Unicode Standard: 3.13.3/prose-10; 3.13.4/prose-6, prose-9, prose-12, prose-15, prose-23] -/
theorem changes_are_in_the_tables :
    less (Nat.lor (havingOne Gen.isChangesWhenCasemappedOfClass) (havingOne Gen.isChangesWhenCasefoldedOfClass))
      (Nat.lor reference.lowercaseMappingTable.used (Nat.lor reference.uppercaseMappingTable.used (Nat.lor reference.titlecaseMappingTable.used (Nat.lor reference.caseFoldingTable.used reference.decompositionMappingTable.used)))) = 0 ∧
    havingOne Gen.isChangesWhenNfkcCasefoldedOfClass = reference.nfkcCasefoldTable.used ∧ [0x149, 0x1F80, 0xC5, 0x378].map changesSaid = [0x149, 0x1F80, 0xC5, 0x378].map changesOf := by
  decide +kernel

/-- spec 061 FR1, FR8: UAX #44 §5.3/table-1, the rows of Case_Folding and of Changes_When_NFKC_Casefolded: no table has a character whose mapping is the character itself. [UAX #44: 5.3/table-1] -/
theorem tables_have_changes :
    (reference.caseFoldingTable.check fun c n => !Nat.beq c n) = true ∧ (reference.nfkcCasefoldTable.check fun c n => !Nat.beq c n) = true ∧ (reference.caseFolding 0x61, reference.nfkcCasefold 0x61) = ([0x61], [0x61]) := by
  decide +kernel

/-- spec 061 FR8: UAX #44 §5.6/prose-6 and §5.6/prose-8: the simple mappings lead to one character each; those to more, and those with a condition, are others: U+00DF in upper case, and a sigma by its place in a word. [UAX #44: 5.6/prose-6/1, 2, prose-8/2] -/
theorem simple_and_special_mappings :
    ([reference.simpleLowercaseMappingTable, reference.simpleUppercaseMappingTable, reference.simpleTitlecaseMappingTable].all fun t => t.check fun _ n => Nat.blt n codePoints) = true ∧
    (reference.simpleUppercaseMapping 0xDF, reference.uppercaseMapping 0xDF) = ([0xDF], [0x53, 0x53]) ∧ (reference.toLowercase [0x391, 0x3A3], reference.toLowercase [0x3A3, 0x391]) = ([0x3B1, 0x3C2], [0x3C3, 0x3B1]) ∧
    (reference.simpleTitlecaseMapping 0x1C4, reference.simpleUppercaseMapping 0x1C4, reference.simpleTitlecaseMapping 0x61) = ([0x1C5], [0x1C4], [0x41]) := by
  decide +kernel

end Unicode.MappingsTest
