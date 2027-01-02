import Unicode.Combination
import Unicode.Normalization.Equivalence
import Unicode.Normalization.Kinds
import Unicode.Normalization.Stability

/-!
# Test cases for the kinds of characters, sequences and decompositions

The examples of chapter 3, §3.6, §3.11 and §3.12, and of UAX #15, §8, §10 and §11; what the chapter says of whole kinds of
characters, for all of them; and what the theorems about exclusions, composites and other encodings refuse.
-/

namespace Unicode.NormalizationTest

open Database

/-! ## Characters that combine (§3.6) -/

/-- spec 061 FR2: D50 to D55: a letter, a private-use character by either choice, a line separator and a format character; an
acute accent, the enclosing mark U+20DD, and U+093F, which is a spacing mark. [Unicode Standard: 3.6.1/prose-3, requirement-1/1, 2, prose-24] -/
theorem kinds_of_characters :
    [0x41, 0x20, 0xE000, 0x2028, 0xAD, 0x301, 0x20DD, 0x93F].map (fun c => (reference.isGraphic c, reference.isBase c)) =
      [(true, true), (true, true), (true, true), (false, false), (false, false), (true, false), (true, false), (true, false)] ∧
    reference.isGraphic 0xE000 false = false ∧ reference.isBase 0xE000 false = false ∧
    [0x301, 0x20DD, 0x93F, 0x41].map (fun c =>
        (reference.isCombining c, reference.isNonspacing c, reference.isEnclosing c, reference.isSpacing c)) =
      [(true, true, false, false), (true, true, true, false), (true, false, false, true), (false, false, false, false)] := by
  decide +kernel

/-- What is the same of every code point as of a class of them: `p` implies `q`, for the tables of two properties by class. -/
def classesImply (p q : Nat → Bool) : Bool := (List.range 8192).all fun k => !p k || q k

/-- spec 061 FR2: what §3.6 says of kinds of characters, for every class of code points, so for every character of every version:
what has a combining class above 0 is a mark; every variation selector is a mark with the class 0 and
Default_Ignorable_Code_Point; and no character has both Grapheme_Extend and Grapheme_Base. [Unicode Standard: 3.6.1/prose-14; 3.6.2/prose-3; 3.6.3/prose-7] -/
theorem kinds_are_as_stated :
    let isMark (k : Nat) : Bool := match Class.generalCategory k with | .Mn | .Mc | .Me => true | _ => false
    let isStarter (k : Nat) : Bool := Nat.beq (Class.canonicalCombiningClass k) 0
    classesImply (!isStarter ·) isMark = true ∧
    classesImply Class.isVariationSelector (fun k => Class.isDefaultIgnorableCodePoint k && isStarter k && isMark k) = true ∧
    classesImply Class.isGraphemeExtend (!Class.isGraphemeBase ·) = true := by
  decide +kernel

/-- spec 061 FR2: D56 and D57: in the example of D56, `c` with a dot below, a caron and an acute accent before an `a`, the first
four are one sequence; a word joiner interrupts one; and what follows a control character is defective. A base without a mark is
no sequence, and each of the two joiners makes one. D61a: the base of a mark, which a defective sequence does not have. -/
theorem combining_sequences_examples :
    reference.combiningSequences [0x63, 0x323, 0x30C, 0x301, 0x61] = [⟨0, 1, 3⟩] ∧
    reference.combiningSequences [0x61, 0x323, 0x2060, 0x301] = [⟨0, 1, 1⟩, ⟨3, 0, 1⟩] ∧
    reference.combiningSequences [0x0D, 0x301, 0x302, 0x61, 0x200D, 0x62] = [⟨1, 0, 2⟩, ⟨3, 1, 1⟩] ∧
    reference.combiningSequences [0x61, 0x200C, 0x62] = [⟨0, 1, 1⟩] ∧
    ((reference.combiningSequences [0x0D, 0x301, 0x61, 0x301]).map CombiningSequence.isDefective) = [true, false] ∧
    [0, 1, 2, 3, 4].map (reference.baseOf? [0x63, 0x323, 0x30C, 0x301, 0x61]) = [none, some 0, some 0, some 0, none] ∧
    [0, 1, 2, 3, 4].map (reference.baseOf? [0x0D, 0x301, 0x61, 0x301, 0x200D]) = [none, none, none, some 2, none] := by
  decide +kernel

/-- spec 061 FR2: D56a: with a Korean syllable block as its base, a sequence is an extended one. -/
theorem extended_sequences_examples :
    reference.combiningSequences [0x1100, 0x1161, 0x11A8, 0x302F] = [⟨2, 1, 1⟩] ∧
    reference.combiningSequences [0x1100, 0x1161, 0x11A8, 0x302F] (isExtended := true) = [⟨0, 3, 1⟩] ∧
    reference.combiningSequences [0x61, 0x301, 0xAC00, 0x11A8, 0x302F] (isExtended := true) = [⟨0, 1, 1⟩, ⟨2, 2, 1⟩] := by
  decide +kernel

/-! ## Korean syllable blocks (§3.12.1) -/

/-- Every text of at most `length` characters of `letters`. -/
def textsOf (letters : List Nat) : (length : Nat) → List (List Nat)
  | 0 => [[]]
  | length + 1 => [] :: letters.flatMap fun c => (textsOf letters length).map (c :: ·)

/-- D134 in jamo: some L, some V, and as many T as there are, or none. -/
def isPlainBlock (text : List Nat) : Bool :=
  let rest := text.dropWhile reference.isLeadingJamo
  let last := rest.dropWhile reference.isVowelJamo
  rest.length < text.length && last.length < rest.length && last.all reference.isTrailingJamo

/-- spec 061 FR2: D122 to D134: for all texts of at most four of these: two leading consonants (the second one is the filler), a
vowel, a trailing consonant, syllables of both kinds, and a letter. What is canonically equivalent to a block of jamo is one
too. [Unicode Standard: 3.12.1/prose-24, prose-25] -/
theorem syllable_blocks_are_as_defined :
    ((textsOf [0x1100, choseongFiller, 0x1161, 0x11A8, 0xAC00, 0xAC01, 0x61] 4).all fun text =>
      reference.isSyllableBlock text == isPlainBlock (reference.decomposition false text)) = true ∧
    reference.isSyllableBlock [0x1100, 0x1100, jungseongFiller, 0x11A8, 0x11A8] = true ∧
    [0xAC00, 0xAC01, 0x1100].map reference.isSyllable = [true, true, false] ∧
    -- The longest one at the beginning of a text, and D58.
    [[0xAC00, 0x11A8, 0x11A8, 0x1161], [0x1100, 0x1100, 0xAC01, 0xAC01], [0x1100, 0x1100], []].map reference.syllableAtStart = [3, 3, 0, 0] ∧
    [[0x61], [0x1100], [0x1100, 0x1161], [0x61, 0x62], [0x301], []].map reference.isGraphemeBaseSequence =
      [true, true, true, false, false, false] ∧
    [0x301, 0x200C, 0x200D, 0xFF9E, 0x61].map reference.isGraphemeExtender = [true, true, false, true, false] := by
  decide +kernel

/-! ## Variation sequences (§3.6.2) -/

/-- spec 061 FR2: one of each kind of character that the text at D57b names as no variation base, and a variation selector; but a
mark can be one, as U+1031 is. D57c and D57d: of the examples <0030, FE00, 20E3> and <1000, FE00, 1031, FE00> the first one has
one variation sequence, and the second one is one combining character sequence and has two of them. [Unicode Standard: 3.6.2/prose-19, prose-24] -/
theorem variation_sequences_examples :
    [0x0A, 0x2060, 0x301, 0x9BE, 0x94D, 0x1161, 0xC5, 0xFE00].map reference.isVariationBase = .replicate 8 false ∧
    [0x30, 0x1000, 0x1031, 0x4E00].map (reference.isVariationBase ·) = .replicate 4 true ∧
    reference.assignedVariation? 0x30 0xFE00 = some (.glyph none) ∧ reference.assignedVariation? 0x30 0xFE0F = some .emojiStyle ∧
    reference.assignedVariation? 0x1000 0xFE00 = some (.glyph none) ∧ reference.assignedVariation? 0x1031 0xFE00 = some (.glyph none) ∧
    reference.combiningSequences [0x1000, 0xFE00, 0x1031, 0xFE00] = [⟨0, 1, 3⟩] ∧
    -- One that is a sequence, and is not assigned.
    reference.isVariationSequence 0x61 0xFE00 = true ∧ reference.assignedVariation? 0x61 0xFE00 = none := by
  decide +kernel

/-- spec 061 FR2: D57h, its three examples: U+FE00 after a control character, at the beginning, and after another selector. [Unicode Standard: 3.6.2/prose-31, requirement-4, prose-32/1 to 4, prose-33, prose-34, prose-35] -/
theorem misplaced_selectors_examples :
    [[0x0D, 0xFE00], [0xFE00, 0x61], [0x61, 0xFE01, 0xFE00], [0x61, 0xFE00, 0x62, 0xFE00]].map reference.misplacedSelectors =
      [[1], [0], [2], []] := by
  decide +kernel

/-- spec 061 FR2: every assigned variation sequence of both versions has a variation base and a variation selector, as D57b to
D57d say. -/
theorem assigned_sequences_are_variation_sequences : ∀ db ∈ editions, (db.variations.toList.all fun (s, _) => match s with
      | [c, selector] => db.isVariationSequence c selector
      | _ => false) = true :=
  of_editions (by decide +kernel) (by decide +kernel)

/-! ## Kinds of decompositions (§3.7, §3.11) -/

/-- spec 061 FR2: the pairs of §3.11.5, D108: <a, acute>, <acute, a>, <diaeresis, acute>, <cedilla, acute> and <acute, cedilla>,
of which only the last one is reorderable. D110: the singleton decomposition of U+2126. D111: the non-starter decompositions of
U+0344 and U+0F73, of which the second one is a starter itself; and U+00C5 has a starter decomposition. [UAX #15: heading-19/prose-3; Unicode Standard: 3.11.6/prose-6] -/
theorem kinds_of_decompositions :
    [(0x61, 0x301), (0x301, 0x61), (0x308, 0x301), (0x327, 0x301), (0x301, 0x327)].map
      (fun (a, b) => reference.isReorderable a b) = [false, false, false, false, true] ∧
    [0x2126, 0x344, 0xF73, 0xC5, 0x61, 0xAC00].map (fun c =>
        (reference.isSingleton c, reference.isExpanding c, reference.isStarterDecomposition c,
          reference.isNonStarterDecomposition c)) =
      [(true, false, false, false), (false, true, false, true), (false, true, false, true), (false, true, true, false),
        (false, false, false, false), (false, true, true, false)] ∧
    [0x2126, 0xC5, 0xFB03, 0x61].map (fun c =>
        (reference.isDecomposable c, reference.isCanonicalDecomposable c, reference.isCompatibilityDecomposable c)) =
      [(true, true, false), (true, true, false), (true, false, true), (false, false, false)] ∧
    [0x344, 0xF73, 0x2126, 0x958, 0xC5, 0xAC00].map reference.isPrimaryComposite = [false, false, false, false, true, true] ∧
    [9, 10, 199, 200].map isFixedPosition = [false, true, true, false] := by
  decide +kernel

/-- spec 061 FR2: D116 and D117: in <007A, 0335, 0327, 0324, 0301> the last one is a non-blocked pair with the first, and by R2
the two become U+017A. What is composed with a starter can be one itself: two vowel signs of Bengali. -/
theorem non_blocked_pairs_examples :
    reference.isNonBlockedPair [0x7A, 0x335, 0x327, 0x324, 0x301] = true ∧
    reference.normalize .nfc [0x7A, 0x335, 0x327, 0x324, 0x301] = [0x17A, 0x335, 0x327, 0x324] ∧
    reference.isNonBlockedPair [0x61, 0x301, 0x302] = false ∧ reference.isNonBlockedPair [0x61, 0x62, 0x301] = false ∧
    reference.isNonBlockedPair [0x61, 0x301] = true ∧ reference.normalize .nfc [0x9C7, 0x9BE] = [0x9CB] := by
  decide +kernel

/-- spec 061 FR2, spec 005 FR13: `exclusions_are_three_kinds` refuses the list alone, and the list without either of the other
kinds; and `composite_iff` refuses a composition that takes what is excluded: U+0958, which has the mapping <0915, 093C>. -/
theorem wrong_exclusions_are_refused :
    let list (c : Nat) := reference.isCompositionExclusion c
    let kinds := [(0x2126, true), (0x344, true), (0x958, true), (0xC5, false)]
    kinds.map (fun (c, _) => reference.isFullCompositionExclusion c) = kinds.map (·.2) ∧
    kinds.map (fun (c, _) => list c) ≠ kinds.map (·.2) ∧
    kinds.map (fun (c, _) => list c || reference.isSingleton c) ≠ kinds.map (·.2) ∧
    kinds.map (fun (c, _) => list c || reference.isNonStarterDecomposition c) ≠ kinds.map (·.2) ∧
    reference.mapping? false 0x958 = some [0x915, 0x93C] ∧ reference.composite? 0x915 0x93C = none := by
  decide +kernel

/-! ## Canonical equivalence, other encodings and older versions -/

/-- spec 061 FR2, spec 005 FR13: `areEquivalent_exchange` is only for marks with different classes: it refuses two with the same
one, and a mark and a starter. -/
theorem wrong_exchanges_are_refused :
    reference.areEquivalent false [0x61, 0x301, 0x327] [0x61, 0x327, 0x301] = true ∧
    reference.areEquivalent false [0x61, 0x301, 0x302] [0x61, 0x302, 0x301] = false ∧
    reference.areEquivalent false [0x61, 0x301, 0x62] [0x61, 0x62, 0x301] = false := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §10, example 1: the offsets 0, 1 and 2 of <212B, 003B> are equivalent to 0, 2 and 3 of <0041, 030A,
037E>, and none is to 1, between the letter and its mark. In texts that are not equivalent, what is after the offsets counts as
well as what is before them. [UAX #15: 10/prose-7/2, prose-8, prose-9, prose-10, prose-11; explains: 10/prose-7/1] -/
theorem equivalent_offsets_examples :
    let x := [0x212B, 0x3B]
    let y := [0x41, 0x30A, 0x37E]
    reference.areEquivalent false x y = true ∧
    [0, 1, 2].map (fun p => [0, 1, 2, 3].filter (reference.areOffsetsEquivalent x p y)) = [[0], [2], [3]] ∧
    reference.areOffsetsEquivalent [0x61, 0x62] 1 [0x61, 0x63] 1 = false ∧
    reference.areOffsetsEquivalent [0x62, 0x61] 1 [0x63, 0x61] 1 = false := by
  decide +kernel

/-- NFD without the ordering. -/
def unordered (text : List Nat) : List Nat := text.flatMap (reference.decompose false)

/-- spec 061 FR2, spec 005 FR13: a comparison character by character tells equivalent texts apart (UAX #15 §10), so `Respects`
refuses it, and `respects_normalize` a form that leaves out the ordering. [UAX #15: 10/prose-1] -/
theorem wrong_processes_are_refused :
    ¬reference.Respects Eq (fun text => text == [0x212B, 0x3B]) ∧
    ¬reference.Respects Eq unordered :=
  ⟨fun h => absurd (h [0x212B, 0x3B] [0x41, 0x30A, 0x37E] (by decide +kernel)) (by decide +kernel),
    fun h => absurd (h [0x71, 0x307, 0x323] [0x71, 0x323, 0x307] (by decide +kernel)) (by decide +kernel)⟩

/-- A set with an a, a circumflex, and the letter that they make, and one without that letter. -/
def lettersAndMark : Transcoding (Fin 3) := .ofPoints [0x61, 0x302, 0xE2] (by decide)
def withoutLetter : Transcoding (Fin 2) := .ofPoints [0x61, 0x302] (by decide)

/-- spec 061 FR2: UAX15-D2 and the three categories: ISO 8859-1 is prenormalized for NFC and not for NFD; a set with marks and
without composites is unnormalizable for NFC and prenormalized for NFD, for these texts; and with the composite it can be
normalized. -/
theorem legacy_encodings_examples :
    latin1.normalize? reference .nfc [0x41, 0xC5] = some [0x41, 0xC5] ∧ latin1.normalize? reference .nfd [0xC5] = none ∧
    lettersAndMark.normalize? reference .nfc [0, 1, 0] = some [2, 0] ∧
    lettersAndMark.normalize? reference .nfd [2] = some [0, 1] ∧
    withoutLetter.normalize? reference .nfc [0, 1] = none ∧ withoutLetter.normalize? reference .nfd [0, 1] = some [0, 1] := by
  decide +kernel

/-- spec 061 FR2, spec 005 FR13: `latin1_isPrenormalized` is only for NFC, which refuses what is no composed form. -/
theorem latin1_is_unnormalizable_in_nfd : latin1.IsUnnormalizable reference .nfd ∧ ¬latin1.IsPrenormalized reference .nfd :=
  ⟨⟨[0xC5], by decide +kernel⟩, fun h => absurd (h [0xC5]) (by decide +kernel)⟩

/-- spec 061 FR2: UAX #15 §11.3: the characters that corrigenda #3 and #4 corrected, in 3.1, 3.2 and now; and characters that 3.2
did not have, which stay and keep apart what is before and after them: U+0358 is a mark of 4.1, and U+1D6A7 is not of these. [UAX #15: 11.2/table-1] -/
theorem older_versions_examples :
    [0xF951, 0x2F868].map (fun c => [(3, 1), (3, 2), (4, 0), (18, 0)].map (reference.normalizeAsIn · .nfc [c])) =
      [[[0x96FB], [0x964B], [0x964B], [0x964B]], [[0x2136A], [0x2136A], [0x36FC], [0x36FC]]] ∧
    reference.normalizeAsIn (3, 2) .nfc [0x61, 0x358, 0x302] = [0x61, 0x358, 0x302] ∧
    reference.normalizeAsIn (4, 1) .nfc [0x61, 0x358, 0x302] = [0xE2, 0x358] ∧
    ["4.0.1", "12.10", "3", "x.y", ""].map versionOf = [some (4, 0), some (12, 10), none, none, none] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §11.5, table 10: a vowel sign of Oriya, a mark and the other vowel sign, as the words of the
specification had it before 4.1; and three jamo with marks after the first one, of which two make an LV syllable, which is a first
character too. With none between them, and in 4.1, nothing is different. [UAX #15: 11.5/requirement-1/1; explains: 11.5/requirement-1/2] -/
theorem problem_sequences_examples :
    reference.normalizeAsIn (3, 2) .nfc [0xB47, 0x301, 0xB3E] (isByLetter := true) = [0xB4B, 0x301] ∧
    reference.normalizeAsIn (3, 2) .nfc [0x1100, 0x300, 0x301, 0x1161, 0x11A8] (isByLetter := true) = [0xAC01, 0x300, 0x301] ∧
    reference.normalizeAsIn (3, 2) .nfd [0xB47, 0x301, 0xB3E] (isByLetter := true) = [0xB47, 0x301, 0xB3E] ∧
    reference.normalizeAsIn (3, 2) .nfc [0xB47, 0x301, 0xB3E] = [0xB47, 0x301, 0xB3E] ∧
    reference.normalizeAsIn (4, 1) .nfc [0xB47, 0x301, 0xB3E] (isByLetter := true) = [0xB47, 0x301, 0xB3E] ∧
    reference.normalizeAsIn (3, 2) .nfc [0xB47, 0xB3E, 0x301] (isByLetter := true) = [0xB4B, 0x301] := by
  decide +kernel

end Unicode.NormalizationTest
