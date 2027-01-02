# UAX #9, #14 and #29, what they say of the values of properties and of Korean blocks

13 statements, each written from its table or its sentence before any program ran on it, as they were then. `Unicode/Properties/BreaksTest.lean` has them as they are now.

Written on Jan 1 2027, 21:59 by the clock of this machine. The first run held 8. 5 did not hold as they were written:
- `words_by_table_3`: the 96 tags are format characters and extend a grapheme too, and of two rows the upper one counts. The example had them in both;
- `sentences_by_table_4`: the same of the tags and of U+00A0; and in two places the file has something else than the table, which `docs/spec-issues/uax29-slips.md` lists;
- `classes_of_lines`: U+00AD has had the class HH since 18.0.0. The example had its class in 17.0.0;
- `unassigned_are_strong` and `mirrors`: Lean did not read them as they were written, so nothing was said of what they say.
The run was made again from this state on Jan 2, with the same five.

```text
/-- The code points with a value of Bidi_Class. -/
private def withType (value : BidiClass) : Nat := having Gen.bidiClassOfClass fun n => BidiClass.ofNat n == value

/-- spec 061 FR1, FR3: UAX #9 §3.2/table-1, a character that its last column names for each of the 23 types, and the digits, signs and spaces that it lists for the weak and the neutral ones. -/
theorem types_by_table_4 :
    [0x200E, 0x200F, 0x61C, 0x30, 0x6F0, 0x2B, 0x2D, 0xB0, 0x20AC, 0x660, 0x66B, 0x66C, 0x3A, 0x2C, 0x2E, 0xA0, 0x300, 0x20DD, 0xAD, 0x2029, 0xA, 0x9, 0x20, 0x2007, 0x2028, 0xC, 0xFFFC].map reference.bidiClass =
      [.L, .R, .AL, .EN, .EN, .ES, .ES, .ET, .ET, .AN, .AN, .AN, .CS, .CS, .CS, .CS, .NSM, .NSM, .BN, .B, .B, .S, .WS, .WS, .WS, .WS, .ON] ∧
    [0x202A, 0x202D, 0x202B, 0x202E, 0x202C, 0x2066, 0x2067, 0x2068, 0x2069].map reference.bidiClass = [.LRE, .LRO, .RLE, .RLO, .PDF, .LRI, .RLI, .FSI, .PDI] ∧
    [0x41, 0x4E00, 0xAC00, 0x966, 0x5D0, 0x7CA, 0x627, 0x710, 0x780].map reference.bidiClass = [.L, .L, .L, .L, .R, .R, .AL, .AL, .AL] := by
  decide +kernel

/-- spec 061 FR1, FR3: UAX #9 §3.2/prose-1 and the rows NSM and BN of §3.2/table-1, of every code point: NSM has only marks that take no room or enclose, and has all of them but eight, which are L so that what is canonically equivalent has the same types, as U+0CBF; and the noncharacters are all neutral to boundaries. -/
theorem nonspacing_marks_by_table_4 :
    less (withType .NSM) (havingCategory [.Mn, .Me]) = 0 ∧ less (havingCategory [.Mn, .Me]) (withType .NSM) = points [0xCBF, 0xCC6, 0x1B3A, 0x1B3C, 0x1B42, 0x11A07, 0x11A08, 0x11C3F] ∧
    [0xCBF, 0xCC6].map reference.bidiClass = [.L, .L] ∧ less (havingOne Gen.isNoncharacterCodePointOfClass) (withType .BN) = 0 ∧ (reference.decompositionMapping 0xCC0, [0xCC0, 0xCBF, 0xCD5].map reference.bidiClass) = ([0xCBF, 0xCD5], [.L, .L, .L]) := by
  decide +kernel

/-- spec 061 FR1, FR3: UAX #9 §3.2/requirement-1: a code point that isn't assigned has a strong type, as the blocks around it have, when nothing says that it is ignored: in a Hebrew block, an Arabic one, and elsewhere. -/
theorem unassigned_are_strong :
    Nat.lor (withType .L) (Nat.lor (withType .R) (Nat.lor (withType .AL) (Nat.lor (withType .BN) (withType .ET)))) |> (less free ·) = 0 ∧
    [0x5FF, 0x74B, 0x378].map (fun c => (reference.generalCategory c, reference.bidiClass c)) = [(.Cn, .R), (.Cn, .AL), (.Cn, .L)] := by
  decide +kernel

/-- spec 061 FR1, FR3: UAX #9 §3.4/prose-19 and §7/requirement-3: two pairs that are mirrors of one another; U+2231, which is mirrored and has no such partner; a letter, which isn't mirrored; and two pairs of which the file says that they only fit best. Every pair is one in both directions. -/
theorem mirrors :
    [0x28, 0x29, 0x22E0, 0x22E1, 0x2231, 0x41].map (fun c => (reference.isBidiMirrored c, reference.bidiMirroringGlyph c)) = [(true, some [0x29]), (true, some [0x28]), (true, some [0x22E1]), (true, some [0x22E0]), (true, none), (false, none)] ∧
    (reference.bidiMirroringGlyphTable.check fun c _ => match reference.bidiMirroringGlyph c with | some [d] => reference.bidiMirroringGlyph d == some [c] | _ => false) = true ∧
    [0x22E0, 0x28].map reference.bestFits.contains = [true, false] := by
  decide +kernel

/-- The code points whose class has a value of Grapheme_Cluster_Break, of Word_Break or of Sentence_Break. -/
private def withCluster (value : GraphemeClusterBreak) : Nat := having Gen.graphemeClusterBreakOfClass fun n => GraphemeClusterBreak.ofNat n == value

private def withWord (value : WordBreak) : Nat := having Gen.wordBreakOfClass fun n => WordBreak.ofNat n == value

private def withSentence (value : SentenceBreak) : Nat := having Gen.sentenceBreakOfClass fun n => SentenceBreak.ofNat n == value

private def withScript (value : Script) : Nat := having Gen.scriptOfClass fun n => Script.ofNat n == value

private def withLine (value : LineBreak) : Nat := having Gen.lineBreakOfClass fun n => LineBreak.ofNat n == value

/-- spec 061 FR1, FR6: UAX #29 §3.1/table-1, its rows CR to Prepend, of every code point. -/
theorem clusters_by_table_2 :
    let prepend := Nat.lor (havingOne Gen.isPrependedConcatenationMarkOfClass) (having Gen.indicSyllabicCategoryOfClass fun n => [IndicSyllabicCategory.Consonant_Preceding_Repha, .Consonant_Prefixed].contains (.ofNat n))
    withCluster .CR = points [0xD] ∧ withCluster .LF = points [0xA] ∧ withCluster .ZWJ = points [0x200D] ∧ withCluster .Regional_Indicator = havingOne Gen.isRegionalIndicatorOfClass ∧ withCluster .Prepend = prepend ∧
    withCluster .Extend = Nat.lor (havingOne Gen.isGraphemeExtendOfClass) (havingOne Gen.isEmojiModifierOfClass) ∧
    withCluster .Control = less (Nat.lor (havingCategory [.Zl, .Zp, .Cc, .Cf]) (Nat.land free (havingOne Gen.isDefaultIgnorableCodePointOfClass))) (Nat.lor (points [0xD, 0xA, 0x200C, 0x200D]) (Nat.lor prepend (havingOne Gen.isGraphemeExtendOfClass))) := by
  decide +kernel

/-- spec 061 FR1, FR6: UAX #29 §3.1/table-1, its rows SpacingMark to LVT, of every code point: the marks that take room, without those of Burmese and two other scripts that the row leaves out, and two letters; the jamo by their type; and the vowels of Kirat Rai. -/
theorem clusters_by_table_2_and_syllables :
    let type (value : HangulSyllableType) := having Gen.hangulSyllableTypeOfClass fun n => HangulSyllableType.ofNat n == value
    withCluster .SpacingMark = less (Nat.lor (havingCategory [.Mc]) (points [0xE33, 0xEB3])) (Nat.lor (withCluster .Extend)
      (ranges [(0x102B, 0x102C), (0x1038, 0x1038), (0x1062, 0x1064), (0x1067, 0x106D), (0x1083, 0x1083), (0x1087, 0x108C), (0x108F, 0x108F), (0x109A, 0x109C), (0x1A61, 0x1A61), (0x1A63, 0x1A64), (0xAA7B, 0xAA7B), (0xAA7D, 0xAA7D), (0x11720, 0x11721)])) ∧
    withCluster .L = type .Leading_Jamo ∧ withCluster .V = Nat.lor (type .Vowel_Jamo) (ranges [(0x16D63, 0x16D63), (0x16D67, 0x16D6A)]) ∧ withCluster .T = type .Trailing_Jamo ∧ withCluster .LV = type .LV_Syllable ∧ withCluster .LVT = type .LVT_Syllable := by
  decide +kernel

/-- spec 061 FR1, FR6: UAX #29 §4.1/table-1, its rows CR to Katakana and Hebrew_Letter to Double_Quote, of every code point. -/
theorem words_by_table_3 :
    let extend := less (Nat.lor (havingOne Gen.isGraphemeExtendOfClass) (Nat.lor (havingCategory [.Mc]) (havingOne Gen.isEmojiModifierOfClass))) (points [0x200D])
    withWord .CR = points [0xD] ∧ withWord .LF = points [0xA] ∧ withWord .Newline = points [0xB, 0xC, 0x85, 0x2028, 0x2029] ∧ withWord .Extend = extend ∧ withWord .ZWJ = points [0x200D] ∧ withWord .Regional_Indicator = havingOne Gen.isRegionalIndicatorOfClass ∧
    withWord .Format = less (havingCategory [.Cf]) (Nat.lor (points [0x200B, 0x200C, 0x200D]) (withCluster .Prepend)) ∧
    withWord .Katakana = Nat.lor (withScript .Katakana) (ranges [(0x3031, 0x3035), (0x309B, 0x309C), (0x30A0, 0x30A0), (0x30FC, 0x30FC), (0xFF70, 0xFF70)]) ∧
    withWord .Hebrew_Letter = Nat.land (withScript .Hebrew) (havingCategory [.Lo]) ∧ withWord .Single_Quote = points [0x27] ∧ withWord .Double_Quote = points [0x22] := by
  decide +kernel

/-- spec 061 FR1, FR6: UAX #29 §4.1/table-1, its row ALetter, of every code point: what is alphabetic and 50 other characters, without ideographs, Katakana, Hiragana, Hebrew letters, marks, and the scripts without spaces. -/
theorem letters_by_table_3 :
    withWord .ALetter = less (Nat.lor (havingOne Gen.isAlphabeticOfClass) (ranges [(0xB8, 0xB8), (0x2C2, 0x2C5), (0x2D2, 0x2D7), (0x2DE, 0x2DF), (0x2E5, 0x2EB), (0x2ED, 0x2ED), (0x2EF, 0x2FF), (0x55A, 0x55C), (0x55E, 0x55E), (0x58A, 0x58A), (0x5F3, 0x5F3), (0x70F, 0x70F),
        (0xA708, 0xA716), (0xA720, 0xA721), (0xA789, 0xA78A), (0xAB5B, 0xAB5B)]))
      (Nat.lor (havingOne Gen.isIdeographicOfClass) (Nat.lor (withWord .Katakana) (Nat.lor (withLine .SA) (Nat.lor (withScript .Hiragana) (Nat.lor (withWord .Extend) (withWord .Hebrew_Letter)))))) := by
  decide +kernel

/-- spec 061 FR1, FR6: UAX #29 §5.1/table-1, its rows CR to Numeric and STerm, of every code point; the two Georgian alphabets are in neither case, and what has a case is no other letter. -/
theorem sentences_by_table_4 :
    let extend := Nat.lor (havingOne Gen.isGraphemeExtendOfClass) (Nat.lor (points [0x200D]) (havingCategory [.Mc]))
    withSentence .CR = points [0xD] ∧ withSentence .LF = points [0xA] ∧ withSentence .Extend = extend ∧ withSentence .Sep = points [0x85, 0x2028, 0x2029] ∧ withSentence .Format = less (havingCategory [.Cf]) (points [0x200C, 0x200D]) ∧
    withSentence .Sp = less (havingOne Gen.isWhiteSpaceOfClass) (points [0x85, 0x2028, 0x2029, 0xD, 0xA]) ∧
    withSentence .Lower = less (havingOne Gen.isLowercaseOfClass) (Nat.lor (havingOne Gen.isGraphemeExtendOfClass) (ranges [(0x10D0, 0x10FA), (0x10FD, 0x10FF)])) ∧
    withSentence .Upper = less (Nat.lor (havingCategory [.Lt]) (havingOne Gen.isUppercaseOfClass)) (ranges [(0x1C90, 0x1CBA), (0x1CBD, 0x1CBF)]) ∧
    withSentence .OLetter = less (Nat.lor (havingOne Gen.isAlphabeticOfClass) (points [0xA0, 0x5F3])) (Nat.lor (withSentence .Lower) (Nat.lor (withSentence .Upper) extend)) ∧ withSentence .Numeric = withLine .NU ∧
    withSentence .ATerm = points [0x2E, 0x2024, 0xFE52, 0xFF0E] ∧ withSentence .STerm = less (havingOne Gen.isSentenceTerminalOfClass) (withSentence .ATerm) := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #14 §heading-13/prose-3: the classes are those of the file, as of these: a letter, an ideograph, a space, a soft hyphen, an opening and a closing mark, a digit, a break, and a mark. -/
theorem classes_of_lines :
    [0x41, 0x4E00, 0x20, 0xAD, 0x28, 0x29, 0x30, 0xA, 0x301, 0x200B, 0x2060].map reference.lineBreak = [.AL, .ID, .SP, .BA, .OP, .CP, .NU, .LF, .CM, .ZW, .WJ] := by
  decide +kernel

/-- Every text of at most `length` characters of `letters`. -/
private def textsOf (letters : List Nat) : (length : Nat) → List (List Nat)
  | 0 => [[]]
  | length + 1 => [] :: letters.flatMap fun c => (textsOf letters length).map (c :: ·)

/-- §8.1/prose-6, its three ways: L+ V+ T*, or L* LV V* T*, or L* LVT T*, by the types of the characters. -/
private def isBlockByExpression (text : List Nat) : Bool :=
  let types := text.map reference.hangulSyllableType
  let rest := types.dropWhile (· == .Leading_Jamo)
  let areLast (types : List HangulSyllableType) : Bool := types.all (· == .Trailing_Jamo)
  let behindVowels (types : List HangulSyllableType) : Bool := areLast (types.dropWhile (· == .Vowel_Jamo))
  match rest with
  | .Vowel_Jamo :: behind => rest.length < types.length && behindVowels behind
  | .LV_Syllable :: behind => behindVowels behind
  | .LVT_Syllable :: behind => areLast behind
  | _ => false

/-- spec 061 FR2, FR6: UAX #29 §8.1/prose-1 to §8.1/prose-6: for all texts of at most four of two leading consonants, a vowel, a trailing consonant, syllables of both kinds and a letter: what is a block by the definition is one by the expressions, and its decomposition is one by the first of them. -/
theorem blocks_by_their_expressions :
    ((textsOf [0x1100, 0xA960, 0x1161, 0x11A8, 0xAC00, 0xAC01, 0x61] 4).all fun text => reference.isSyllableBlock text == isBlockByExpression text && isBlockByExpression text == isBlockByExpression (reference.decomposition false text)) = true := by
  decide +kernel

/-- spec 061 FR2, FR6: UAX #29 §8.1/prose-2 and §8.1/prose-7: each of the 11,172 syllables is a block by itself, and the sequence of the two or three jamo that it is made of has it as its NFC. -/
theorem syllables_are_blocks :
    ((List.range 11172).all fun i => match reference.decompose false (0xAC00 + i) with
      | [l, v] => reference.hangulSyllableType l == .Leading_Jamo && reference.hangulSyllableType v == .Vowel_Jamo && reference.compose [l, v] == [0xAC00 + i]
      | [l, v, t] => reference.hangulSyllableType l == .Leading_Jamo && reference.hangulSyllableType v == .Vowel_Jamo && reference.hangulSyllableType t == .Trailing_Jamo && reference.compose [l, v, t] == [0xAC00 + i]
      | _ => false) = true ∧
    [[0xAC00], [0xAC01], [0xD7A3]].map reference.isSyllableBlock = [true, true, true] := by
  decide +kernel

/-- spec 061 FR2, FR6: UAX #29 §8.1/requirement-1 and §8.1/requirement-2: a filler in the place of a leading consonant that isn't there, and one in that of a vowel; a trailing consonant alone is no block, and is one behind both fillers. -/
theorem fillers :
    [[0x115F, 0x1161], [0x1100, 0x1160], [0x1100, 0x1160, 0x11A8], [0x11A8], [0x115F, 0x1160, 0x11A8], [0x1100], [0x1161]].map reference.isSyllableBlock = [true, true, true, false, true, false, false] := by
  decide +kernel
```
