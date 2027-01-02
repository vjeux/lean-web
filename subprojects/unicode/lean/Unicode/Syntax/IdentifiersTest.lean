import Unicode.Sets
import Unicode.Syntax.Identifiers

/-!
# What UAX #31 says of its properties, held against the data of every code point, and its examples

Each statement names its sentence.
-/

namespace Unicode.IdentifiersTest

open Database

/-- The code points for which a table of the classes has 1, each as a bit. -/
private def withOne (db : Database) (t : Table) : Nat := db.classesTable.within (t.bits (Nat.beq · 1))

/-- The code points with one of some categories, each as a bit. -/
private def withCategory (values : List GeneralCategory) : Nat := reference.classesTable.within (Gen.generalCategoryOfClass.bits fun n => values.contains (GeneralCategory.ofNat n))

/-- Some code points, each as a bit. -/
private def points (all : List Nat) : Nat := all.foldl (fun set c => Nat.lor set (Nat.shiftLeft 1 c)) 0

/-- What a set has and another one doesn't. -/
private def less (a b : Nat) : Nat := Nat.xor a (Nat.land a b)

/-- spec 061 FR12: UAX #31 §1.1/prose-2 and §1.1/prose-3: what identifiers, syntax and white space are made of has no character in common, and an identifier can go on with whatever it can begin with, of ID and of XID. [UAX #31: 4/requirement-2/1; explains: 4/requirement-2/2] -/
theorem sets_are_disjoint :
    (let (start, xstart, goes, xgoes) := (withOne reference Gen.isIdStartOfClass, withOne reference Gen.isXidStartOfClass, withOne reference Gen.isIdContinueOfClass, withOne reference Gen.isXidContinueOfClass)
     let (signs, space) := (withOne reference Gen.isPatternSyntaxOfClass, withOne reference Gen.isPatternWhiteSpaceOfClass)
     (Nat.land goes signs, Nat.land xgoes signs, Nat.land goes space, Nat.land signs space, less start goes, less xstart xgoes) = (0, 0, 0, 0, 0, 0)) := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §4/requirement-3: both versions have the same characters for syntax and for white space. [UAX #31: 1.1/prose-4; 4/requirement-3/1, 2] -/
theorem syntax_is_the_same_in_both_versions :
    withOne v17_0_0 Gen.isPatternSyntaxOfClass = withOne v18_0_0 Gen.isPatternSyntaxOfClass ∧ withOne v17_0_0 Gen.isPatternWhiteSpaceOfClass = withOne v18_0_0 Gen.isPatternWhiteSpaceOfClass := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2/requirement-16 and §2.5/prose-8: what can begin an identifier, or go on with one, in 17.0.0 can in 18.0.0. So every identifier by the one is one by the other. [UAX #31: 1.1/requirement-1; 2/requirement-16/1, 2; 2.5/prose-8/1, 2] -/
theorem identifiers_are_stable :
    (less (withOne v17_0_0 Gen.isXidStartOfClass) (withOne v18_0_0 Gen.isXidStartOfClass), less (withOne v17_0_0 Gen.isXidContinueOfClass) (withOne v18_0_0 Gen.isXidContinueOfClass)) = (0, 0) := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2/table-1: ID_Start and ID_Continue of all code points, from the categories and the lists that the table names; XID_Start and XID_Continue are these without the characters of §5.1 (`modifications_for_nfkc`). -/
theorem properties_by_table_2 :
    (let signs := Nat.lor (withOne reference Gen.isPatternSyntaxOfClass) (withOne reference Gen.isPatternWhiteSpaceOfClass)
     let start := less (Nat.lor (withCategory [.Lu, .Ll, .Lt, .Lm, .Lo, .Nl]) (withOne reference Gen.isOtherIdStartOfClass)) signs
     withOne reference Gen.isIdStartOfClass = start ∧
      withOne reference Gen.isIdContinueOfClass = less (Nat.lor start (Nat.lor (withCategory [.Mn, .Mc, .Nd, .Pc]) (withOne reference Gen.isOtherIdContinueOfClass))) signs) := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2.1/prose-1 and §2.2/prose-1: no enclosing mark is in an identifier, as U+20DD; of the modifier letters all but U+037A and U+2E2F are, and no modifier symbol, as U+00A8. [UAX #31: 2.2/prose-1/1, 3; explains: 2.2/prose-1/2, 4] -/
theorem marks_and_modifiers :
    Nat.land (withCategory [.Me]) (withOne reference Gen.isXidContinueOfClass) = 0 ∧ less (withCategory [.Lm]) (withOne reference Gen.isXidStartOfClass) = points [0x37A, 0x2E2F, 0xFF9E, 0xFF9F] ∧
    less (withCategory [.Lm]) (withOne reference Gen.isIdStartOfClass) = points [0x2E2F] ∧ Nat.land (withCategory [.Sk]) (withOne reference Gen.isXidContinueOfClass) = 0 ∧
    ([0x20DD, 0x20E0].map reference.generalCategory, reference.generalCategory 0xA8) = ([.Me, .Me], .Sk) := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2.1/requirement-1: a letter with any number of marks behind it is an identifier, in all forms. [UAX #31: 2.1/requirement-1/1] -/
theorem letters_with_marks :
    reference.isIdentifier [0x61, 0x301, 0x323, 0x308] = true ∧ [Form.nfc, .nfd, .nfkc, .nfkd].map (fun form => reference.isIdentifier (reference.normalize form [0x61, 0x301, 0x323, 0x308])) = .replicate 4 true ∧
    less (withCategory [.Mn, .Mc]) (withOne reference Gen.isXidContinueOfClass) = 0 := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2.3/requirement-2, the first sentence: every variation selector and both joiners can be in an identifier, and not every character that is ignored: U+00AD can't. [UAX #31: 2.3/requirement-2/1; explains: 2.3/requirement-2/2 to 7] -/
theorem ignorable_characters :
    less (Nat.lor (withOne reference Gen.isVariationSelectorOfClass) (withOne reference Gen.isJoinControlOfClass)) (withOne reference Gen.isXidContinueOfClass) = 0 ∧
    (reference.isDefaultIgnorableCodePoint 0xAD, reference.isXidContinue 0xAD) = (true, false) := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2.3/prose-3 and §5/requirement-6, the third sentence: of all code points, those that the folding for identifiers takes out are those that are ignored: what `CaselessMatching.identifier` compares has none of them. [UAX #31: 5/requirement-6/3; explains: 5/requirement-6/7, 8] -/
theorem ignored_when_compared :
    (reference.nfkcCasefoldTable.check fun c n => (textOf n).isEmpty == reference.isDefaultIgnorableCodePoint c) = true ∧
    less (withOne reference Gen.isDefaultIgnorableCodePointOfClass) reference.nfkcCasefoldTable.used = 0 ∧
    reference.isCaselessMatch .identifier [0x46, 0x200D, 0x6F, 0xAD, 0x6F] [0x66, 0x4F, 0x4F] = true := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §5/requirement-6, the fifth and the sixth sentence: without NFD before it the folding for identifiers would part two equivalent texts: an iota below and an acute accent, in two orders. [UAX #31: 5/requirement-6/5, 6; explains: 5/requirement-6/1, 2, 4] -/
theorem decomposed_before_folding :
    reference.areEquivalent false [0x61, 0x345, 0x301] [0x61, 0x301, 0x345] = true ∧ reference.toNFKCCasefold [0x61, 0x345, 0x301] ≠ reference.toNFKCCasefold [0x61, 0x301, 0x345] ∧
    reference.isCaselessMatch .identifier [0x61, 0x345, 0x301] [0x61, 0x301, 0x345] = true := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2.5/prose-3 and §2.5/prose-6: the two lists that keep characters in identifiers that their categories would take out, whole, of all code points. -/
theorem characters_kept_for_stability :
    withOne reference Gen.isOtherIdStartOfClass = points [0x1885, 0x1886, 0x2118, 0x212E, 0x309B, 0x309C] ∧
    withOne reference Gen.isOtherIdContinueOfClass = points [0xB7, 0x387, 0x1369, 0x136A, 0x136B, 0x136C, 0x136D, 0x136E, 0x136F, 0x1370, 0x1371, 0x19DA, 0x200C, 0x200D, 0x30FB, 0xFF65] := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2/prose-23 to §2/prose-26: a definition with digits at the beginning as well takes an A with U+19DA, which is no digit any more and was one in 5.2, and not that alone. With all that ever was a digit it takes both. [UAX #31: 2/prose-24, prose-25/1 to 3] -/
theorem digits_at_the_beginning :
    let isStart (c : Nat) := reference.isXidStart c || reference.generalCategory c == .Nd
    let isIdentifier (isStart : Nat → Bool) := isIdentifierWith isStart reference.isXidContinue fun _ => false
    reference.generalCategory 0x19DA = .No ∧ [[0x41, 0x19DA], [0x19DA], [0x19D1]].map (isIdentifier isStart) = [true, false, true] ∧
    [[0x41, 0x19DA], [0x19DA], [0x19D1]].map (isIdentifier fun c => isStart c || c == 0x19DA) = [true, true, true] := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2/prose-4, each part of the syntax: with a hyphen for the middle a word may have some, each between two others, and none at an end. [UAX #31: 2/prose-11/1, 2] -/
theorem words_with_a_middle :
    let isIdentifier (text : String) := isIdentifierWith reference.isXidStart reference.isXidContinue (· == 0x2D) (text.toList.map Char.toNat)
    ["a", "a1", "a-b", "a-b-c1", "ab-1"].map isIdentifier = .replicate 5 true ∧ ["", "1a", "-a", "a-", "a--b", "a b", "a-b-"].map isIdentifier = .replicate 7 false := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §2/prose-10: the default identifiers, which begin with no underscore and no digit, and have no hyphen. [UAX #31: 2/prose-10/1, 2] -/
theorem default_identifiers :
    ["a", "été", "x_1", "变量"].map (fun s => reference.isIdentifier (s.toList.map Char.toNat)) = .replicate 4 true ∧ ["", "_x", "1x", "a-b", "a b", "a+b"].map (fun s => reference.isIdentifier (s.toList.map Char.toNat)) = .replicate 6 false := by
  decide +kernel

/-! ## White space -/

/-- spec 061 FR12: UAX #31 §4.1/prose-2 to §4.1/prose-11, and §4/requirement-2: of all code points, eleven are white space: seven that end a line, two that are ignored, and two that are horizontal space. U+00A0 and U+3000 are none. [UAX #31: 4/requirement-2/1; 4.1/prose-3, prose-4, prose-5, prose-6, prose-7, prose-8, requirement-7, prose-11/1, 2] -/
theorem kinds_of_white_space :
    withOne reference Gen.isPatternWhiteSpaceOfClass = points [0x9, 0xA, 0xB, 0xC, 0xD, 0x20, 0x85, 0x200E, 0x200F, 0x2028, 0x2029] ∧
    [0xA, 0xB, 0xC, 0xD, 0x85, 0x2028, 0x2029].map reference.patternSpace? = .replicate 7 (some .endOfLine) ∧ [0x200E, 0x200F].map reference.patternSpace? = .replicate 2 (some .ignorable) ∧
    [0x20, 0x9].map reference.patternSpace? = .replicate 2 (some .horizontal) ∧ [0xA0, 0x3000, 0x61, 0x61C].map reference.patternSpace? = .replicate 4 none := by
  decide +kernel

/-! ## §5 -/

/-- Whether the value No says of a character that NFKC changes it. -/
private def isFilteredAsSaid (c _ : Nat) : Bool := (reference.quickCheckOf .nfkc c == .No) == (reference.normalize .nfkc [c] != [c])

-- The kernel takes the characters in parts, for all of them at once would need more memory than a small machine has.
private theorem filtered_first : reference.decompositionMappingTable.checkWithin 0 0x2100 isFilteredAsSaid = true := by decide +kernel
private theorem filtered_second : reference.decompositionMappingTable.checkWithin 0x2100 0xF900 isFilteredAsSaid = true := by decide +kernel
private theorem filtered_third : reference.decompositionMappingTable.checkWithin 0xF900 0x1D400 isFilteredAsSaid = true := by decide +kernel
private theorem filtered_last : reference.decompositionMappingTable.checkFrom 0x1D400 isFilteredAsSaid = true := by decide +kernel

/-- spec 061 FR12: UAX #31 §5/prose-2: a character that is not its own NFKC is one with the value No, of all code points that have a compatibility mapping; what has Maybe is its own, and only a text can tell. -/
theorem filtered_by_nfkc : reference.decompositionMappingTable.check isFilteredAsSaid = true ∧ reference.quickCheckOf .nfkc 0x41 = .Yes :=
  ⟨Table.check_of_parts (Table.checkWithin_append filtered_first filtered_second) (Table.checkFrom_of_within filtered_third filtered_last), by decide +kernel⟩

/-- spec 061 FR12: UAX #31 §5/prose-3: what the property calls changed by folding is every character whose NFD the folding changes; U+01F0 is not, though its folding is another text, one that is canonically equivalent to it. -/
theorem filtered_by_folding :
    (reference.caseFoldingTable.check fun c _ => reference.isChangesWhenCasefolded c == (reference.toCasefold (reference.normalize .nfd [c]) != reference.normalize .nfd [c])) = true ∧
    (reference.isChangesWhenCasefolded 0x1F0, reference.toCasefold [0x1F0], reference.normalize .nfd [0x1F0]) = (false, [0x6A, 0x30C], [0x6A, 0x30C]) ∧
    less (withOne reference Gen.isChangesWhenCasefoldedOfClass) reference.caseFoldingTable.used = 0 := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §5.1/prose-1, §5.1.1/prose-1 to §5.1.1/prose-5, and §5.1.2/requirement-1: what XID takes out of ID, of all code points: four characters that behave like marks, from the beginning only; and, from the middle as well, U+037A, the two sound marks that stand alone, and
sixteen Arabic presentation forms. [UAX #31: 5.1/prose-1/1, 2; 5.1.1/prose-1/3, prose-2, prose-3, prose-4; 5.1.2/requirement-1/1; explains: 5.1.1/prose-1/1; 5.1.2/requirement-1/2] -/
theorem modifications_for_nfkc :
    (let (start, xstart, goes, xgoes) := (withOne reference Gen.isIdStartOfClass, withOne reference Gen.isXidStartOfClass, withOne reference Gen.isIdContinueOfClass, withOne reference Gen.isXidContinueOfClass)
     let out := points [0x37A, 0x309B, 0x309C, 0xFC5E, 0xFC5F, 0xFC60, 0xFC61, 0xFC62, 0xFC63, 0xFDFA, 0xFDFB, 0xFE70, 0xFE72, 0xFE74, 0xFE76, 0xFE78, 0xFE7A, 0xFE7C, 0xFE7E]
     less xstart start = 0 ∧ less xgoes goes = 0 ∧ less goes xgoes = out ∧ less start xstart = Nat.lor out (points [0xE33, 0xEB3, 0xFF9E, 0xFF9F])) := by
  decide +kernel

/-- spec 061 FR12, spec 005 FR13: UAX #31 §5.1.1/prose-1: with ID in the place of XID an identifier's NFKC would be none: U+0E33 becomes a mark and a vowel, U+037A a space and a mark. So `isIdentifier_normalize` is about these properties. [UAX #31: 5.1/prose-1/1, 2; 5.1.1/prose-1/2] -/
theorem identifiers_by_id_are_not_closed :
    let isIdentifier := isIdentifierWith reference.isIdStart reference.isIdContinue fun _ => false
    [[0xE33], [0x37A]].map isIdentifier = [true, true] ∧ [[0xE33], [0x37A]].map (fun text => isIdentifier (reference.normalize .nfkc text)) = [false, false] ∧
    reference.isIdentifier [0xE01, 0xE33] = true := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §5.1.3/prose-5: U+0345 can't begin an identifier, and what it becomes in upper case and by folding can; its lower case is itself. No identifier begins with it, so `isIdentifier_toUppercase` needs no exception. [UAX #31: 5.1.3/prose-5/1, 2; explains: 5.1.3/prose-5/3] -/
theorem iota_below :
    (reference.isXidStart 0x345, reference.isXidContinue 0x345) = (false, true) ∧
    [reference.toUppercase [0x345], reference.toCasefold [0x345], reference.toLowercase [0x345]].map (fun text => (text, reference.isIdentifier text)) = [([0x399], true), ([0x3B9], true), ([0x345], false)] := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §5.1.3/table-3, the second row, §5.1.3/prose-8 and §5.1.3/table-4: each character of the six rows is in no identifier, and its NFKC and NFKD are of characters that are: of letters or of digits. [UAX #31: 5.1.3/prose-8/1, 2] -/
theorem symbols_that_become_identifiers :
    let rows : List (Nat × Nat × GeneralCategory) := [(0x2070, 1, .No), (0x20A8, 1, .Sc), (0x2116, 1, .So), (0x2120, 3, .So), (0x2460, 20, .No), (0x3300, 167, .So)]
    (rows.all fun (first, count, category) => (List.range count).all fun i =>
      reference.generalCategory (first + i) == category && !reference.isXidContinue (first + i) &&
        [Form.nfkc, .nfkd].all fun form => (reference.normalize form [first + i]).all reference.isXidContinue) = true ∧
    (reference.isIdentifier [0x2116], reference.isIdentifier (reference.normalize .nfkc [0x2116])) = (false, true) := by
  decide +kernel

/-- spec 061 FR12: UAX #31 §5.1.3/table-5: its two exceptions of old are none any more: U+0374 and U+0387 can be in an identifier as U+02B9 and U+00B7 can, to which they are equivalent. [UAX #31: 5.1.3/requirement-1/1, 2] -/
theorem former_exceptions :
    [(0x374, 0x2B9), (0x387, 0xB7)].map (fun (c, d) => (reference.normalize .nfc [c] == [d], reference.isXidContinue c, reference.isXidContinue d, reference.isXidStart c == reference.isXidStart d, reference.isIdStart c == reference.isIdStart d)) =
      .replicate 2 (true, true, true, true, true) := by
  decide +kernel

end Unicode.IdentifiersTest
