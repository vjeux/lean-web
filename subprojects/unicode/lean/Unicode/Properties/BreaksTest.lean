import Unicode.Combination
import Unicode.Database
import Unicode.Entries
import Unicode.Hangul
import Unicode.Normalization.Forms
import Unicode.Properties.PointSets

/-!
# The types of bidirectional text and the values for breaks, by the tables of UAX #9 and UAX #29

The values are those of the files, which both annexes call the normative ones. Here the tables of the annexes, which say by other properties which characters have a value, are held to them for every code point. Where a character is in two rows of a table of UAX #29, the upper one counts (§1.1/prose-12). What a table says and its file doesn't
have is in `docs/spec-issues/uax29-slips.md`.
-/

namespace Unicode.BreaksTest

open Database PointSets

/-! ## Bidi_Class (UAX #9 §3.1.1, §3.2) and mirrors (§3.4, §7) -/

/-- The code points with a value of Bidi_Class. -/
private def withType (value : BidiClass) : Nat := having Gen.bidiClassOfClass fun n => BidiClass.ofNat n == value

/-- spec 061 FR1, FR3: UAX #9 §3.2/table-1, a character that its last column names for each of the 23 types, and the digits, signs and spaces that it lists for the weak and the neutral ones. [UAX #9: 3.2/prose-1/1] -/
theorem types_by_table_4 :
    [0x200E, 0x200F, 0x61C, 0x30, 0x6F0, 0x2B, 0x2D, 0xB0, 0x20AC, 0x660, 0x66B, 0x66C, 0x3A, 0x2C, 0x2E, 0xA0, 0x300, 0x20DD, 0xAD, 0x2029, 0xA, 0x9, 0x20, 0x2007, 0x2028, 0xC, 0xFFFC].map reference.bidiClass =
      [.L, .R, .AL, .EN, .EN, .ES, .ES, .ET, .ET, .AN, .AN, .AN, .CS, .CS, .CS, .CS, .NSM, .NSM, .BN, .B, .B, .S, .WS, .WS, .WS, .WS, .ON] ∧
    [0x202A, 0x202D, 0x202B, 0x202E, 0x202C, 0x2066, 0x2067, 0x2068, 0x2069].map reference.bidiClass = [.LRE, .LRO, .RLE, .RLO, .PDF, .LRI, .RLI, .FSI, .PDI] ∧
    [0x41, 0x4E00, 0xAC00, 0x966, 0x5D0, 0x7CA, 0x627, 0x710, 0x780].map reference.bidiClass = [.L, .L, .L, .L, .R, .R, .AL, .AL, .AL] := by
  decide +kernel

/-- spec 061 FR1, FR3: UAX #9 §3.2/prose-1 and the rows NSM and BN of §3.2/table-1, of every code point: NSM has only marks that take no room or enclose, and has all of them but eight, which are L so that what is canonically equivalent has the same types, as U+0CBF; and the noncharacters are all neutral to boundaries. [UAX #9: 3.2/prose-1/2, 3] -/
theorem nonspacing_marks_by_table_4 :
    less (withType .NSM) (havingCategory [.Mn, .Me]) = 0 ∧ less (havingCategory [.Mn, .Me]) (withType .NSM) = points [0xCBF, 0xCC6, 0x1B3A, 0x1B3C, 0x1B42, 0x11A07, 0x11A08, 0x11C3F] ∧
    [0xCBF, 0xCC6].map reference.bidiClass = [.L, .L] ∧ less (havingOne Gen.isNoncharacterCodePointOfClass) (withType .BN) = 0 ∧ (reference.decompositionMapping 0xCC0, [0xCC0, 0xCBF, 0xCD5].map reference.bidiClass) = ([0xCBF, 0xCD5], [.L, .L, .L]) := by
  decide +kernel

/-- spec 061 FR1, FR3: UAX #9 §3.2/requirement-1: a code point that isn't assigned has a strong type, as the blocks around it have, when nothing says that it is ignored: in a Hebrew block, an Arabic one, and elsewhere. [UAX #9: 3.1.1/prose-1/2; 3.2/requirement-1/1, 4; explains: 3.2/requirement-1/2, 3] -/
theorem unassigned_are_strong :
    less free (Nat.lor (withType .L) (Nat.lor (withType .R) (Nat.lor (withType .AL) (Nat.lor (withType .BN) (withType .ET))))) = 0 ∧
    [0x5FF, 0x74B, 0x378].map (fun c => (reference.generalCategory c, reference.bidiClass c)) = [(.Cn, .R), (.Cn, .AL), (.Cn, .L)] := by
  decide +kernel

/-- spec 061 FR1, FR3: UAX #9 §3.4/prose-19 and §7/requirement-3: two pairs that are mirrors of one another; U+2231, which is mirrored and has no such partner; a letter, which isn't mirrored; and two pairs of which the file says that they only fit best. Every pair is one in both directions. [UAX #9: 7/requirement-3/1 to 5] -/
theorem mirrors :
    [0x28, 0x29, 0x22E0, 0x22E1, 0x2231, 0x41].map (fun c => (reference.isBidiMirrored c, reference.bidiMirroringGlyph c)) = [(true, some [0x29]), (true, some [0x28]), (true, some [0x22E1]), (true, some [0x22E0]), (true, none), (false, none)] ∧
    (reference.bidiMirroringGlyphTable.check fun c _ => match reference.bidiMirroringGlyph c with | some [d] => reference.bidiMirroringGlyph d == some [c] | _ => false) = true ∧
    [0x22E0, 0x28].map reference.bestFits.contains = [true, false] := by
  decide +kernel

/-! ## Values for breaks (UAX #29 §3.1, §4.1, §5.1) -/

/-- The code points whose class has a value of Grapheme_Cluster_Break, of Word_Break or of Sentence_Break. -/
private def withCluster (value : GraphemeClusterBreak) : Nat := having Gen.graphemeClusterBreakOfClass fun n => GraphemeClusterBreak.ofNat n == value

private def withWord (value : WordBreak) : Nat := having Gen.wordBreakOfClass fun n => WordBreak.ofNat n == value

private def withSentence (value : SentenceBreak) : Nat := having Gen.sentenceBreakOfClass fun n => SentenceBreak.ofNat n == value

private def withScript (value : Script) : Nat := having Gen.scriptOfClass fun n => Script.ofNat n == value

private def withLine (value : LineBreak) : Nat := having Gen.lineBreakOfClass fun n => LineBreak.ofNat n == value

/-- spec 061 FR1, FR4: UAX #29 §3.1/table-1, its rows CR to Prepend, of every code point. The row Control has the 96 tags too, which are format characters, and stands above Extend; the file has them as Extend (`uax29-slips`). [UAX #29: 3.1/prose-1/1, 2] -/
theorem clusters_by_table_2 :
    let prepend := Nat.lor (havingOne Gen.isPrependedConcatenationMarkOfClass) (having Gen.indicSyllabicCategoryOfClass fun n => [IndicSyllabicCategory.Consonant_Preceding_Repha, .Consonant_Prefixed].contains (.ofNat n))
    withCluster .CR = points [0xD] ∧ withCluster .LF = points [0xA] ∧ withCluster .ZWJ = points [0x200D] ∧ withCluster .Regional_Indicator = havingOne Gen.isRegionalIndicatorOfClass ∧ withCluster .Prepend = prepend ∧
    withCluster .Extend = Nat.lor (havingOne Gen.isGraphemeExtendOfClass) (havingOne Gen.isEmojiModifierOfClass) ∧
    withCluster .Control = less (Nat.lor (havingCategory [.Zl, .Zp, .Cc, .Cf]) (Nat.land free (havingOne Gen.isDefaultIgnorableCodePointOfClass))) (Nat.lor (points [0xD, 0xA, 0x200C, 0x200D]) (Nat.lor (havingOne Gen.isPrependedConcatenationMarkOfClass) (range 0xE0020 0xE007F))) := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #29 §3.1/table-1, its rows SpacingMark to LVT, of every code point: the marks that take room, without those of Burmese and two other scripts that the row leaves out, and two letters; the jamo by their type; and the vowels of Kirat Rai. -/
theorem clusters_by_table_2_and_syllables :
    let type (value : HangulSyllableType) := having Gen.hangulSyllableTypeOfClass fun n => HangulSyllableType.ofNat n == value
    withCluster .SpacingMark = less (Nat.lor (havingCategory [.Mc]) (points [0xE33, 0xEB3])) (Nat.lor (withCluster .Extend)
      (ranges [(0x102B, 0x102C), (0x1038, 0x1038), (0x1062, 0x1064), (0x1067, 0x106D), (0x1083, 0x1083), (0x1087, 0x108C), (0x108F, 0x108F), (0x109A, 0x109C), (0x1A61, 0x1A61), (0x1A63, 0x1A64), (0xAA7B, 0xAA7B), (0xAA7D, 0xAA7D), (0x11720, 0x11721)])) ∧
    withCluster .L = type .Leading_Jamo ∧ withCluster .V = Nat.lor (type .Vowel_Jamo) (ranges [(0x16D63, 0x16D63), (0x16D67, 0x16D6A)]) ∧ withCluster .T = type .Trailing_Jamo ∧ withCluster .LV = type .LV_Syllable ∧ withCluster .LVT = type .LVT_Syllable := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #29 §4.1/table-1, its rows CR to Katakana and Hebrew_Letter to Double_Quote, of every code point. The 96 tags are format characters and extend a grapheme too, and the row for that is the upper one. [UAX #29: 1.1/prose-12/1 to 3; 4.1/prose-1/1, 2] -/
theorem words_by_table_3 :
    let extend := less (Nat.lor (havingOne Gen.isGraphemeExtendOfClass) (Nat.lor (havingCategory [.Mc]) (havingOne Gen.isEmojiModifierOfClass))) (points [0x200D])
    withWord .CR = points [0xD] ∧ withWord .LF = points [0xA] ∧ withWord .Newline = points [0xB, 0xC, 0x85, 0x2028, 0x2029] ∧ withWord .Extend = extend ∧ withWord .ZWJ = points [0x200D] ∧ withWord .Regional_Indicator = havingOne Gen.isRegionalIndicatorOfClass ∧
    withWord .Format = less (havingCategory [.Cf]) (Nat.lor (points [0x200B, 0x200C, 0x200D]) (Nat.lor (withCluster .Prepend) extend)) ∧ Nat.land (havingCategory [.Cf]) extend = Nat.lor (points [0x200C]) (range 0xE0020 0xE007F) ∧
    withWord .Katakana = Nat.lor (withScript .Katakana) (ranges [(0x3031, 0x3035), (0x309B, 0x309C), (0x30A0, 0x30A0), (0x30FC, 0x30FC), (0xFF70, 0xFF70)]) ∧
    withWord .Hebrew_Letter = Nat.land (withScript .Hebrew) (havingCategory [.Lo]) ∧ withWord .Single_Quote = points [0x27] ∧ withWord .Double_Quote = points [0x22] := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #29 §4.1/table-1, its row ALetter, of every code point: what is alphabetic and 65 other characters, without ideographs, Katakana, Hiragana, Hebrew letters, marks, and the scripts without spaces. -/
theorem letters_by_table_3 :
    withWord .ALetter = less (Nat.lor (havingOne Gen.isAlphabeticOfClass) (ranges [(0xB8, 0xB8), (0x2C2, 0x2C5), (0x2D2, 0x2D7), (0x2DE, 0x2DF), (0x2E5, 0x2EB), (0x2ED, 0x2ED), (0x2EF, 0x2FF), (0x55A, 0x55C), (0x55E, 0x55E), (0x58A, 0x58A), (0x5F3, 0x5F3), (0x70F, 0x70F),
        (0xA708, 0xA716), (0xA720, 0xA721), (0xA789, 0xA78A), (0xAB5B, 0xAB5B)]))
      (Nat.lor (havingOne Gen.isIdeographicOfClass) (Nat.lor (withWord .Katakana) (Nat.lor (withLine .SA) (Nat.lor (withScript .Hiragana) (Nat.lor (withWord .Extend) (withWord .Hebrew_Letter)))))) := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #29 §4.1/table-1, its rows MidNumLet to MidNum and those of four values that nothing has any more, of every code point. -/
theorem middles_by_table_3 :
    withWord .MidNumLet = points [0x2E, 0x2018, 0x2019, 0x2024, 0xFE52, 0xFF07, 0xFF0E] ∧ withWord .MidLetter = points [0x3A, 0xB7, 0x387, 0x55F, 0x5F4, 0x2027, 0xFE13, 0xFE55, 0xFF1A] ∧
    withWord .MidNum = less (Nat.lor (withLine .IS) (points [0x66C, 0xFE50, 0xFE54, 0xFF0C, 0xFF1B])) (points [0x3A, 0xFE13, 0x2E, 0xB7, 0x387]) ∧
    [WordBreak.E_Base, .E_Modifier, .Glue_After_Zwj, .E_Base_GAZ].map withWord = [0, 0, 0, 0] ∧ [GraphemeClusterBreak.E_Base, .E_Modifier, .Glue_After_Zwj, .E_Base_GAZ].map withCluster = [0, 0, 0, 0] := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #29 §4.1/table-1, its rows Numeric to WSegSpace, of every code point. -/
theorem numbers_and_spaces_by_table_3 :
    withWord .Numeric = less (Nat.lor (withLine .NU) (havingCategory [.Nd])) (points [0x66C]) ∧ withWord .ExtendNumLet = Nat.lor (havingCategory [.Pc]) (points [0x202F]) ∧ withWord .WSegSpace = less (havingCategory [.Zs]) (withLine .GL) := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #29 §5.1/table-1, its rows CR to Numeric and STerm, of every code point; the two Georgian alphabets are in neither case, and what has a case is no other letter. U+00A0 is white space and named among the other letters, and the row for spaces is the upper one; the tags extend, as they do for words. Two rows are not what the
file has (`uax29-slips`): numbers are the decimal digits too, and not only those of which Line_Break has Numeric; and the format characters that have it are numbers. [UAX #29: 1.1/prose-12/1 to 3; 5.1/prose-1/1, 2] -/
theorem sentences_by_table_4 :
    let extend := Nat.lor (havingOne Gen.isGraphemeExtendOfClass) (Nat.lor (points [0x200D]) (havingCategory [.Mc]))
    withSentence .CR = points [0xD] ∧ withSentence .LF = points [0xA] ∧ withSentence .Extend = extend ∧ withSentence .Sep = points [0x85, 0x2028, 0x2029] ∧
    withSentence .Format = less (havingCategory [.Cf]) (Nat.lor extend (withLine .NU)) ∧ Nat.land (havingCategory [.Cf]) (withLine .NU) = points [0x600, 0x601, 0x602, 0x603, 0x604, 0x605, 0x6DD, 0x890, 0x891, 0x8E2, 0x110BD, 0x110CD] ∧
    withSentence .Sp = less (havingOne Gen.isWhiteSpaceOfClass) (points [0x85, 0x2028, 0x2029, 0xD, 0xA]) ∧
    withSentence .Lower = less (havingOne Gen.isLowercaseOfClass) (Nat.lor (havingOne Gen.isGraphemeExtendOfClass) (ranges [(0x10D0, 0x10FA), (0x10FD, 0x10FF)])) ∧
    withSentence .Upper = less (Nat.lor (havingCategory [.Lt]) (havingOne Gen.isUppercaseOfClass)) (ranges [(0x1C90, 0x1CBA), (0x1CBD, 0x1CBF)]) ∧
    withSentence .OLetter = less (Nat.lor (havingOne Gen.isAlphabeticOfClass) (points [0xA0, 0x5F3])) (Nat.lor (withSentence .Lower) (Nat.lor (withSentence .Upper) (Nat.lor extend (withSentence .Sp)))) ∧
    withSentence .Numeric = Nat.lor (withLine .NU) (havingCategory [.Nd]) ∧ less (havingCategory [.Nd]) (withLine .NU) = ranges [(0x1B50, 0x1B59), (0xA9D0, 0xA9D9), (0xAA50, 0xAA59), (0xFF10, 0xFF19), (0x11066, 0x1106F), (0x11950, 0x11959), (0x11F50, 0x11F59), (0x16130, 0x16139)] ∧
    withSentence .ATerm = points [0x2E, 0x2024, 0xFE52, 0xFF0E] ∧ withSentence .STerm = less (havingOne Gen.isSentenceTerminalOfClass) (withSentence .ATerm) := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #29 §5.1/table-1, its rows SContinue and Close, of every code point. -/
theorem continuations_by_table_4 :
    withSentence .SContinue = points [0x2C, 0x2D, 0x3A, 0x3B, 0x37E, 0x55D, 0x60C, 0x60D, 0x7F8, 0x1802, 0x1808, 0x2013, 0x2014, 0x3001, 0xFE10, 0xFE11, 0xFE13, 0xFE14, 0xFE31, 0xFE32, 0xFE50, 0xFE51, 0xFE54, 0xFE55, 0xFE58, 0xFE63, 0xFF0C, 0xFF0D, 0xFF1A, 0xFF1B, 0xFF64] ∧
    withSentence .Close = less (Nat.lor (havingCategory [.Ps, .Pe]) (withLine .QU)) (Nat.lor (points [0x5F3]) (Nat.lor (withSentence .ATerm) (withSentence .STerm))) := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #14 §heading-13/prose-3: the classes are those of the file, as of these: a letter, an ideograph, a space, a soft hyphen, which has HH since 18.0.0 and had BA before (§heading-103/prose-4), an opening and a closing mark, a digit, a break, and a mark. [UAX #14: heading-13/prose-3/1, 2] -/
theorem classes_of_lines :
    [0x41, 0x4E00, 0x20, 0xAD, 0x28, 0x29, 0x30, 0xA, 0x301, 0x200B, 0x2060].map reference.lineBreak = [.AL, .ID, .SP, .HH, .OP, .CP, .NU, .LF, .CM, .ZW, .WJ] ∧ v17_0_0.lineBreak 0xAD = .BA := by
  decide +kernel

/-! ## Korean syllable blocks (UAX #29 §8.1) -/

/-- Whether all types are those of trailing consonants. -/
private def areTrailing (types : List HangulSyllableType) : Bool := types.all (· == .Trailing_Jamo)

/-- Any number of vowels, and any number of trailing consonants behind them: V* T*. -/
private def areBehind : List HangulSyllableType → Bool
  | .Vowel_Jamo :: types => areBehind types
  | types => areTrailing types

/-- §8.1/prose-6, its three ways: L+ V+ T*, or L* LV V* T*, or L* LVT T*, by the types of the characters. `isBehind` says that a leading consonant is in front of them. -/
private def areBlock : (isBehind : Bool) → List HangulSyllableType → Bool
  | _, .Leading_Jamo :: types => areBlock true types
  | isBehind, .Vowel_Jamo :: types => isBehind && areBehind types
  | _, .LV_Syllable :: types => areBehind types
  | _, .LVT_Syllable :: types => areTrailing types
  | _, _ => false

private theorem jongseong_goes_on (db : Database) (text : List Nat) {length found : Nat} (hf : found = length) :
    decide (db.syllableAfter .jongseong length found text = length + text.length) = areTrailing (text.map db.hangulSyllableType) := by
  induction text generalizing length found with
  | nil => simp [syllableAfter, areTrailing, hf]
  | cons c text ih =>
    rw [syllableAfter, List.map_cons]
    cases ht : db.hangulSyllableType c with
    | Trailing_Jamo =>
      have := ih (length := length + 1) rfl
      simp only [areTrailing] at this ⊢
      rw [List.all_cons, ← this, List.length_cons, show length + (text.length + 1) = length + 1 + text.length by omega]; rfl
    | _ => simp only [areTrailing, List.all_cons, SyllablePart.next, hf, List.length_cons]; simp

private theorem jungseong_goes_on (db : Database) (text : List Nat) {length found : Nat} (hf : found = length) :
    decide (db.syllableAfter .jungseong length found text = length + text.length) = areBehind (text.map db.hangulSyllableType) := by
  induction text generalizing length found with
  | nil => simp [syllableAfter, areBehind, areTrailing, hf]
  | cons c text ih =>
    rw [syllableAfter, List.map_cons]
    cases ht : db.hangulSyllableType c with
    | Vowel_Jamo =>
      rw [areBehind, ← ih (length := length + 1) rfl, List.length_cons, show length + (text.length + 1) = length + 1 + text.length by omega]; rfl
    | Trailing_Jamo =>
      have := jongseong_goes_on db text (length := length + 1) rfl
      simp only [areTrailing] at this
      simp only [areBehind, areTrailing, List.all_cons]
      rw [← this, List.length_cons, show length + (text.length + 1) = length + 1 + text.length by omega]; rfl
    | _ => simp only [areBehind, areTrailing, List.all_cons, SyllablePart.next, hf, List.length_cons]; simp

private theorem choseong_goes_on (db : Database) (text : List Nat) {length : Nat} (hl : length ≠ 0) :
    decide (db.syllableAfter .choseong length 0 text = length + text.length) = areBlock true (text.map db.hangulSyllableType) := by
  induction text generalizing length with
  | nil => simp [syllableAfter, areBlock, Ne.symm hl]
  | cons c text ih =>
    rw [syllableAfter, List.map_cons, List.length_cons, show length + (text.length + 1) = length + 1 + text.length by omega]
    cases ht : db.hangulSyllableType c with
    | Leading_Jamo => exact ih (by omega)
    | Vowel_Jamo | LV_Syllable => exact jungseong_goes_on db text rfl
    | LVT_Syllable => exact jongseong_goes_on db text rfl
    | _ => exact decide_eq_false (show ¬ 0 = length + 1 + text.length by omega)

/-- spec 061 FR2, FR4: UAX #29 §8.1/prose-1 to §8.1/prose-6, of every text and version: what is a block by the definition is one by the three expressions. [UAX #29: 8.1/prose-3, prose-4, prose-5/1, 2] -/
theorem blocks_by_their_expressions (db : Database) (text : List Nat) : db.isSyllableBlock text = areBlock false (text.map db.hangulSyllableType) := by
  cases text with
  | nil => rfl
  | cons c text =>
    rw [isSyllableBlock, List.isEmpty_cons, Bool.not_false, Bool.true_and, syllableAtStart, syllableAfter, List.map_cons, List.length_cons, Nat.add_comm text.length 1]
    cases ht : db.hangulSyllableType c with
    | Leading_Jamo => exact choseong_goes_on db text (by omega)
    | LV_Syllable => exact jungseong_goes_on db text rfl
    | LVT_Syllable => exact jongseong_goes_on db text rfl
    | _ => exact decide_eq_false (show ¬ 0 = 1 + text.length by omega)

/-- Every text of at most `length` characters of `letters`. -/
private def textsOf (letters : List Nat) : (length : Nat) → List (List Nat)
  | 0 => [[]]
  | length + 1 => [] :: letters.flatMap fun c => (textsOf letters length).map (c :: ·)

/-- spec 061 FR2, FR4: UAX #29 §8.1/prose-1 to §8.1/prose-6, of all texts of at most four of two leading consonants, a vowel, a trailing consonant, syllables of both kinds and a letter: the decomposition of a text is a block exactly when the text is one, and then by the first of the expressions, for it has no syllables. -/
theorem decomposed_blocks :
    ((textsOf [0x1100, 0xA960, 0x1161, 0x11A8, 0xAC00, 0xAC01, 0x61] 4).all fun text =>
      let types := (reference.decomposition false text).map reference.hangulSyllableType
      areBlock false (text.map reference.hangulSyllableType) == areBlock false types && types.all fun type => type != .LV_Syllable && type != .LVT_Syllable) = true := by
  decide +kernel

/-- spec 061 FR2, FR4: UAX #29 §8.1/prose-2: the code points with one of the two types of syllables are the 11,172 precomposed ones, and each of these is a block by itself. -/
theorem syllables_are_blocks :
    having Gen.hangulSyllableTypeOfClass (fun n => [HangulSyllableType.LV_Syllable, .LVT_Syllable].contains (.ofNat n)) = range 0xAC00 0xD7A3 ∧
    ∀ (db : Database) (c : Nat), db.isSyllable c = true → db.isSyllableBlock [c] = true := by
  refine ⟨by decide +kernel, fun db c h => ?_⟩
  simp only [isSyllable, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h <;> simp only [isSyllableBlock, syllableAtStart, syllableAfter, h] <;> rfl

/-- spec 061 FR2, FR4: UAX #29 §8.1/prose-7: a modern block is one of 19 leading consonants, one of 21 vowels, and nothing or one of 27 trailing consonants. Each of them has a precomposed character, which is composed of these, and is decomposed to them. [UAX #29: 8.1/prose-7] -/
theorem modern_blocks_have_a_syllable {l v t : Nat} (hl : l < 19) (hv : v < 21) (ht : t < 27) :
    Hangul.compose? (0x1100 + l) (0x1161 + v) = some (0xAC00 + (l * 588 + v * 28)) ∧
    Hangul.compose? (0xAC00 + (l * 588 + v * 28)) (0x11A8 + t) = some (0xAC00 + (l * 588 + v * 28 + (t + 1))) ∧
    Hangul.decomposition? (0xAC00 + (l * 588 + v * 28)) = some [0x1100 + l, 0x1161 + v] ∧
    Hangul.decomposition? (0xAC00 + (l * 588 + v * 28 + (t + 1))) = some [0x1100 + l, 0x1161 + v, 0x11A8 + t] := by
  have h1 : Hangul.index? (0xAC00 + (l * 588 + v * 28)) = some (l * 588 + v * 28) := Hangul.index?_iff.2 ⟨rfl, by omega⟩
  have h2 : Hangul.index? (0xAC00 + (l * 588 + v * 28 + (t + 1))) = some (l * 588 + v * 28 + (t + 1)) := Hangul.index?_iff.2 ⟨rfl, by omega⟩
  refine ⟨Hangul.compose_iff_of_index.2 (.inl (by omega)), Hangul.compose_iff_of_index.2 (.inr ⟨l * 588 + v * 28, by omega⟩), ?_, ?_⟩
  · rw [Hangul.decomposition?, h1]
    dsimp only
    rw [show Nat.mod (l * 588 + v * 28) Hangul.TCount = 0 from show (l * 588 + v * 28) % 28 = 0 by omega,
      show Nat.div (l * 588 + v * 28) Hangul.NCount = l from show (l * 588 + v * 28) / 588 = l by omega,
      show Nat.div (Nat.mod (l * 588 + v * 28) Hangul.NCount) Hangul.TCount = v from show (l * 588 + v * 28) % 588 / 28 = v by omega]
    rfl
  · rw [Hangul.decomposition?, h2]
    dsimp only
    rw [show Nat.mod (l * 588 + v * 28 + (t + 1)) Hangul.TCount = t + 1 from show (l * 588 + v * 28 + (t + 1)) % 28 = t + 1 by omega,
      show Nat.div (l * 588 + v * 28 + (t + 1)) Hangul.NCount = l from show (l * 588 + v * 28 + (t + 1)) / 588 = l by omega,
      show Nat.div (Nat.mod (l * 588 + v * 28 + (t + 1)) Hangul.NCount) Hangul.TCount = v from show (l * 588 + v * 28 + (t + 1)) % 588 / 28 = v by omega,
      show Hangul.LBase = 0x1100 from rfl, show Hangul.VBase = 0x1161 from rfl]
    show some [_, _, Hangul.TBase + (t + 1)] = _
    rw [show Hangul.TBase + (t + 1) = 0x11A8 + t by rw [show Hangul.TBase = 0x11A7 from rfl]; omega]

/-- spec 061 FR2, FR4: UAX #29 §8.1/requirement-1 and §8.1/requirement-2: a filler in the place of a leading consonant that isn't there, and one in that of a vowel; a trailing consonant alone is no block, and is one behind both fillers. -/
theorem fillers :
    [[0x115F, 0x1161], [0x1100, 0x1160], [0x1100, 0x1160, 0x11A8], [0x11A8], [0x115F, 0x1160, 0x11A8], [0x1100], [0x1161]].map reference.isSyllableBlock = [true, true, true, false, true, false, false] := by
  decide +kernel

end Unicode.BreaksTest
