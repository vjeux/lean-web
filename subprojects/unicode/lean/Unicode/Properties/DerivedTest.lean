import Unicode.Database
import Unicode.Derived
import Unicode.Entries
import Unicode.Properties.PointSets

/-!
# What properties are made of, and what of them stays, by UAX #44 §5.3, §5.10 and §5.14

`Unicode.Derived` has the ten core properties. The others that the annex derives are here, each for every code point.
-/

namespace Unicode.DerivedPropertiesTest

open Database PointSets

/-! ## Derived properties (§5.3, §5.5) -/

/-- What `classes_are_derived` says, of the sets of classes. -/
private theorem sets_of_classes_are_derived :
    withOne Gen.isChangesWhenCasemappedOfClass = withOne Gen.isChangesWhenLowercasedOfClass ||| withOne Gen.isChangesWhenUppercasedOfClass ||| withOne Gen.isChangesWhenTitlecasedOfClass ∧
    Gen.graphemeClusterBreakOfClass.bits (GraphemeClusterBreak.ofNat · == .Extend) = withOne Gen.isGraphemeExtendOfClass ||| withOne Gen.isEmojiModifierOfClass ∧
    without (withOne Gen.isUnifiedIdeographOfClass) (withOne Gen.isIdeographicOfClass) = 0 ∧
    Gen.generalCategoryOfClass.bits (GeneralCategory.ofNat · == .Nd) = Gen.numericTypeOfClass.bits (NumericType.ofNat · == .Decimal) ∧
    without (Gen.canonicalCombiningClassOfClass.bits (· != 0)) (Gen.generalCategoryOfClass.bits fun n => GeneralCategory.ofNat n == .Mn || GeneralCategory.ofNat n == .Mc) = 0 ∧
    withOne Gen.isFullCompositionExclusionOfClass = Gen.nfcQuickCheckOfClass.bits (QuickCheck.ofNat · == .No) ∧
    without (Gen.bidiPairedBracketTypeOfClass.bits (BidiPairedBracketType.ofNat · != .None)) (withOne Gen.isBidiMirroredOfClass) = 0 := by
  decide +kernel

private theorem tables_have_their_shape : ∀ t ∈ [Gen.isChangesWhenCasemappedOfClass, Gen.isChangesWhenLowercasedOfClass, Gen.isChangesWhenUppercasedOfClass, Gen.isChangesWhenTitlecasedOfClass, Gen.graphemeClusterBreakOfClass, Gen.isGraphemeExtendOfClass,
    Gen.isEmojiModifierOfClass, Gen.isUnifiedIdeographOfClass, Gen.isIdeographicOfClass, Gen.generalCategoryOfClass, Gen.numericTypeOfClass, Gen.canonicalCombiningClassOfClass, Gen.isFullCompositionExclusionOfClass, Gen.nfcQuickCheckOfClass,
    Gen.bidiPairedBracketTypeOfClass, Gen.isBidiMirroredOfClass], t.isShaped = true ∧ t.half = 4096 := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.3/table-1, of every class, and so of every code point: what changes when its case is mapped is what changes in one of three ways; what extends a cluster is what extends a grapheme, or a modifier of emoji; the unified ideographs are ideographic; an exclusion from composition has No for NFC. And §5.10.1/prose-8 and
§5.10.1/prose-9: only marks have a combining class, and the decimal numbers are those with a decimal value. [UAX #44: 2.1.2/requirement-1/2, 3; 5.3/table-1; explains: 2.1.2/requirement-1/1; Unicode Standard: 3.5.8/prose-2, requirement-1/1, 4; 3.13.1/prose-3, prose-5] -/
theorem classes_are_derived (db : Database) (c : Nat) :
    db.isChangesWhenCasemapped c = (db.isChangesWhenLowercased c || db.isChangesWhenUppercased c || db.isChangesWhenTitlecased c) ∧
    (db.graphemeClusterBreak c == .Extend) = (db.isGraphemeExtend c || db.isEmojiModifier c) ∧ (db.isUnifiedIdeograph c && !db.isIdeographic c) = false ∧
    (db.generalCategory c == .Nd) = (db.numericType c == .Decimal) ∧ (db.canonicalCombiningClass c != 0 && !(db.generalCategory c == .Mn || db.generalCategory c == .Mc)) = false ∧
    db.isFullCompositionExclusion c = (db.nfcQuickCheck c == .No) ∧ (db.bidiPairedBracketType c != .None && !db.isBidiMirrored c) = false := by
  have hk : db.classOf c < 8192 := Nat.mod_lt _ (by decide)
  have bit {t : Table} (h : t.isShaped = true ∧ t.half = 4096) (p : Nat → Bool) : (t.bits p).testBit (db.classOf c) = p (t.get (db.classOf c)) := by
    have hk : db.classOf c < 2 * t.half := by rw [h.2]; exact hk
    rw [Table.testBit_bits h.1]
    simp only [hk, decide_true, Bool.true_and]
  have same {a b : Nat} (h : a = b) : a.testBit (db.classOf c) = b.testBit (db.classOf c) := by rw [h]
  have hs := tables_have_their_shape
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := sets_of_classes_are_derived
  replace h1 := same h1; replace h2 := same h2; replace h3 := same h3; replace h4 := same h4; replace h5 := same h5; replace h6 := same h6; replace h7 := same h7
  simp only [withOne, testBit_without, Nat.testBit_or, Nat.zero_testBit, bit s1, bit s2, bit s3, bit s4, bit s5, bit s6, bit s7, bit s8, bit s9, bit s10, bit s11, bit s12, bit s13, bit s14, bit s15, bit s16]
    at h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- spec 061 FR1: UAX #44 §5.3/table-1, the row of Default_Ignorable_Code_Point, with each of its exceptions. [UAX #44: 5.3/table-1; 5.5/table-1] -/
theorem ignorable_code_points_are_derived :
    havingOne Gen.isDefaultIgnorableCodePointOfClass = less (Nat.lor (havingOne Gen.isOtherDefaultIgnorableCodePointOfClass) (Nat.lor (havingCategory [.Cf]) (havingOne Gen.isVariationSelectorOfClass)))
      (Nat.lor (havingOne Gen.isWhiteSpaceOfClass) (Nat.lor (ranges [(0xFFF9, 0xFFFB), (0x13430, 0x1343F)]) (havingOne Gen.isPrependedConcatenationMarkOfClass))) ∧
    [0xAD, 0x2060, 0xFE00, 0x115F, 0x600, 0xFFF9, 0x20].map (fun c => (property? "Default_Ignorable_Code_Point").map (·.value reference c)) = [true, true, true, true, false, false, false].map (fun b => some (.binary b)) := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.3/table-1, more rows: the regional indicators are 26; the modifiers of emoji five; the hexadecimal digits are those of ASCII and their wide forms; each bracket's partner has it as its own and is of the other kind; what has another character as its mirrored glyph is mirrored. [UTS #51: 1.4.4/prose-2, prose-3/1; 1.4.5/prose-3; 2.4/table-1; explains: 1.4.4/prose-3/2; UAX #44: 5.3/table-1; Unicode Standard: 3.13.4/prose-23] -/
theorem rows_of_table_9 :
    havingOne Gen.isRegionalIndicatorOfClass = range 0x1F1E6 0x1F1FF ∧ havingOne Gen.isEmojiModifierOfClass = range 0x1F3FB 0x1F3FF ∧ havingOne Gen.isAsciiHexDigitOfClass = ranges [(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)] ∧
    havingOne Gen.isHexDigitOfClass = ranges [(0x30, 0x39), (0x41, 0x46), (0x61, 0x66), (0xFF10, 0xFF19), (0xFF21, 0xFF26), (0xFF41, 0xFF46)] ∧
    (reference.bidiPairedBracketTable.check fun c _ => match reference.bidiPairedBracket c with
      | some [d] => reference.bidiPairedBracket d == some [c] && reference.bidiPairedBracketType c != reference.bidiPairedBracketType d
      | _ => false) = true ∧
    less (having Gen.bidiPairedBracketTypeOfClass fun n => BidiPairedBracketType.ofNat n != .None) reference.bidiPairedBracketTable.used = 0 ∧ less reference.bidiMirroringGlyphTable.used (havingOne Gen.isBidiMirroredOfClass) = 0 := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.3/table-1, the rows of `PropList.txt` that name their characters, or how many kinds of them there are: the signs that control directions and joining, the noncharacters, white space, the selectors of variations, the signs of descriptions of ideographs by how many parts they put together, vowels that stand
before their consonant, and dashes, which are punctuation but for the signs of mathematics and one swung dash. [UAX #44: 5.3/table-1] -/
theorem rows_of_the_list_of_properties :
    havingOne Gen.isBidiControlOfClass = ranges [(0x61C, 0x61C), (0x200E, 0x200F), (0x202A, 0x202E), (0x2066, 0x2069)] ∧ havingOne Gen.isJoinControlOfClass = range 0x200C 0x200D ∧
    havingOne Gen.isNoncharacterCodePointOfClass = Nat.lor (range 0xFDD0 0xFDEF) (ranges ((List.range 17).map fun p => (0x10000 * p + 0xFFFE, 0x10000 * p + 0xFFFF))) ∧
    havingOne Gen.isWhiteSpaceOfClass = Nat.lor (ranges [(0x9, 0xD), (0x85, 0x85)]) (havingCategory [.Zs, .Zl, .Zp]) ∧ havingOne Gen.isVariationSelectorOfClass = ranges [(0x180B, 0x180D), (0x180F, 0x180F), (0xFE00, 0xFE0F), (0xE0100, 0xE01EF)] ∧
    havingOne Gen.isIdsUnaryOperatorOfClass = range 0x2FFE 0x2FFF ∧ havingOne Gen.isIdsBinaryOperatorOfClass = ranges [(0x2FF0, 0x2FF1), (0x2FF4, 0x2FFD), (0x31EF, 0x31EF)] ∧ havingOne Gen.isIdsTrinaryOperatorOfClass = range 0x2FF2 0x2FF3 ∧
    havingOne Gen.isLogicalOrderExceptionOfClass = ranges [(0xE40, 0xE44), (0xEC0, 0xEC4), (0x19B5, 0x19B7), (0x19BA, 0x19BA), (0xAAB5, 0xAAB6), (0xAAB9, 0xAAB9), (0xAABB, 0xAABC)] ∧
    havingOne Gen.isDashOfClass = Nat.lor (havingCategory [.Pd]) (points [0x2053, 0x207B, 0x208B, 0x2212]) ∧ [0x2053, 0x207B, 0x208B, 0x2212].map reference.generalCategory = [.Po, .Sm, .Sm, .Sm] := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.3/table-1, the rows of Diacritic, Extender, Soft_Dotted, the marks of punctuation, Cased and Changes_When_Casemapped: what each of them has, and a character that shows that two that seem the same are not: U+005E is a diacritic and no mark, U+0363 a mark and no diacritic, U+00AA is cased and no mapping changes it, and a
comma ends a part of a text and no sentence. [UAX #44: 5.3/table-1] -/
theorem examples_of_table_9 :
    [0x5E, 0x363, 0x300].map (fun c => (reference.isDiacritic c, reference.generalCategory c == .Mn)) = [(true, false), (false, true), (true, true)] ∧ [0x640, 0x30FC, 0x3005, 0x61].map reference.isExtender = [true, true, true, false] ∧ [0x69, 0x6A, 0x131].map reference.isSoftDotted = [true, true, false] ∧
    [0x2E, 0x2C, 0x61].map (fun c => (reference.isTerminalPunctuation c, reference.isSentenceTerminal c)) = [(true, true), (true, false), (false, false)] ∧ [0x22, 0x300C, 0x27, 0x60].map reference.isQuotationMark = [true, true, true, false] ∧
    [0x41, 0xAA].map (fun c => (reference.isCased c, reference.isChangesWhenCasemapped c)) = [(true, true), (true, false)] ∧ (reference.isDeprecated 0x149, reference.isDeprecated 0x14A) = (true, false) ∧
    (reference.isBidiMirrored 0x2231, reference.bidiMirroringGlyph 0x2231, reference.isBidiMirrored 0x28, reference.bidiMirroringGlyph 0x28) = (true, none, true, some [0x29]) := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.3/table-1, the rows of Radical, Equivalent_Unified_Ideograph and Unified_Ideograph: every radical but U+2E80, and 20 strokes, have an ideograph that stands for the same, and it is a unified one; no unified ideograph has a decomposition; those of the block of compatibility that are unified are twelve; and U+3007 is ideographic
and not unified. [UAX #44: 5.3/table-1] -/
theorem rows_of_ideographs :
    less (havingOne Gen.isRadicalOfClass) reference.equivalentUnifiedIdeographTable.used = points [0x2E80] ∧ less reference.equivalentUnifiedIdeographTable.used (havingOne Gen.isRadicalOfClass) = ranges [(0x31C6, 0x31C6), (0x31CF, 0x31E1)] ∧
    (reference.equivalentUnifiedIdeographTable.check fun c _ => match reference.equivalentUnifiedIdeograph c with | some [d] => reference.isUnifiedIdeograph d | _ => false) = true ∧
    Nat.land (havingOne Gen.isUnifiedIdeographOfClass) reference.decompositionMappingTable.used = 0 ∧
    Nat.land (havingOne Gen.isUnifiedIdeographOfClass) (range 0xF900 0xFAFF) = points [0xFA0E, 0xFA0F, 0xFA11, 0xFA13, 0xFA14, 0xFA1F, 0xFA21, 0xFA23, 0xFA24, 0xFA27, 0xFA28, 0xFA29] ∧
    Nat.land (havingOne Gen.isIdeographicOfClass) (range 0x3000 0x303F) = ranges [(0x3006, 0x3007), (0x3021, 0x3029), (0x3038, 0x303A)] ∧ Nat.land (havingOne Gen.isUnifiedIdeographOfClass) (range 0x3000 0x303F) = 0 := by
  decide +kernel

/-- The value of a number of the table of numeric values, as `Class.numericValue` reads it. -/
private def numberOf : Nat → Option Rat
  | 0 => none
  | n + 1 => numbers[n]?.map fun (above, below) => mkRat above below

/-- The number in the table of numeric values that stands for a whole number, or 0. -/
private def placeOf (n : Nat) : Nat := match numbers.findIdx? (· == ((n : Int), 1)) with | some i => i + 1 | none => 0

/-- Of the numbers from 0 to 9 each is in the table once, so that `placeOf` finds all classes with it. -/
private theorem digits_are_there_once : (List.range 10).all (fun n => numberOf (placeOf n) == some (n : Rat) && (numbers.filter fun (above, below) => mkRat above below == n).length == 1) = true := by decide +kernel

private theorem numericValue_eq (k : Nat) : Class.numericValue k = numberOf (Gen.numericValueOfClass.get k) := by unfold Class.numericValue numberOf; rfl

/-- spec 061 FR1: UAX #44 §5.3/table-1, the rows of numbers, and §5.4/prose-6 and §5.4/prose-7: what has a type has a number and nothing else has one; a decimal digit has one from 0 to 9, and the code point behind it the next one; U+00B2 is a digit, U+00BC a fraction, and U+4E00 a number by the data for ideographs. [UAX #44: 5.3/table-1; 5.4/prose-7/1 to 6] -/
theorem rows_of_numbers :
    (let type (values : List NumericType) := Gen.numericTypeOfClass.bits fun n => values.contains (.ofNat n)
     let number (p : Rat → Bool) := Gen.numericValueOfClass.bits fun n => (numberOf n).any p
     let digits (n : Nat) := reference.classesTable.within (type [.Decimal] &&& Gen.numericValueOfClass.bits (Nat.beq · (placeOf n)))
     type [.Decimal, .Digit, .Numeric] = number (fun _ => true) ∧ without (type [.Decimal, .Digit]) (number fun n => n.den == 1 && 0 ≤ n.num && n.num ≤ 9) = 0 ∧
     (List.range 9).all (fun n => digits (n + 1) == Nat.shiftLeft (digits n) 1) = true ∧ digits 0 ≠ 0) ∧
    [0x31, 0xB2, 0xBC, 0x4E00, 0x2155, 0xF33].map (fun c => (reference.numericType c, (reference.numericValue c).map fun n => (n.num, n.den))) =
      [(.Decimal, some (1, 1)), (.Digit, some (2, 1)), (.Numeric, some (1, 4)), (.Numeric, some (1, 1)), (.Numeric, some (1, 5)), (.Numeric, some (-1, 2))] := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.3/table-1, the row of digits that are not decimal: none of them came after 6.3, and 2/3 is a whole fraction here and not the decimal number of some places that the file has in front of it (§5.9.1/prose-4). [UAX #44: 5.3/table-1] -/
theorem digits_are_old :
    withClass reference (fun k => Class.numericType k == .Digit && Nat.blt (Age.ctorIdx .V6_2) (Class.age k).ctorIdx) = 0 ∧ (reference.numericValue 0x2154).map (fun n => (n.num, n.den)) = some (2, 3) := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.4/requirement-1 and §5.3/table-1, the row of Joining_Type: marks and format characters are transparent, but for nineteen format characters that `DerivedJoiningType.txt` lists with other values, and the letter U+1E94B is transparent too, which is why that file is taken. [UAX #44: 2.1.2/requirement-3; 5.3/table-1] -/
theorem joining_types_by_the_derived_file :
    Nat.xor (having Gen.joiningTypeOfClass fun n => JoiningType.ofNat n == .Transparent) (havingCategory [.Mn, .Me, .Cf]) =
      points [0x600, 0x601, 0x602, 0x603, 0x604, 0x605, 0x6DD, 0x890, 0x891, 0x8E2, 0x180E, 0x200C, 0x200D, 0x2066, 0x2067, 0x2068, 0x2069, 0x110BD, 0x110CD, 0x1E94B] ∧
    [0x628, 0x200D, 0x200C, 0x64E].map reference.joiningType = [.Dual_Joining, .Join_Causing, .Non_Joining, .Transparent] := by
  decide +kernel

/-! ## Indic_Conjunct_Break (§5.3.1) -/

/-- UAX #44 §5.3.1/prose-3 and §5.3.1/prose-4: the scripts whose conjuncts are made with a virama. -/
private def viramaScripts : List Script := [.Balinese, .Bengali, .Devanagari, .Gujarati, .Javanese, .Malayalam, .Oriya, .Telugu]

/-- UAX #44 §5.3.1/prose-5 and §5.3.1/prose-6: those whose conjuncts are made with an invisible sign. -/
private def stackerScripts : List Script := [.Chakma, .Dives_Akuru, .Kawi, .Kharoshthi, .Khmer, .Tai_Tham, .Meetei_Mayek, .Myanmar, .Soyombo, .Sundanese, .Tulu_Tigalari, .Zanabazar_Square]

/-- The classes with one of some scripts among their Script_Extensions, which are the script itself where a class has no set of them. -/
private def withScripts (scripts : List Script) : Nat :=
  (Gen.scriptExtensionsOfClass.bits (· == 0) &&& Gen.scriptOfClass.bits fun n => scripts.contains (.ofNat n)) |||
    Gen.scriptExtensionsOfClass.bits fun | 0 => false | n + 1 => (setsOfScripts[n]?.getD []).any scripts.contains

/-- UAX #44 §5.3.1/prose-10 to §5.3.1/prose-17: the classes with each value, but for U+1B0B, U+1B0C and U+200C. -/
private def linkers : Nat := withScripts (viramaScripts ++ stackerScripts) &&& Gen.indicSyllabicCategoryOfClass.bits fun n => [IndicSyllabicCategory.Virama, .Invisible_Stacker, .Consonant_With_Stacker].contains (.ofNat n)

private def consonants : Nat :=
  let category (value : IndicSyllabicCategory) := Gen.indicSyllabicCategoryOfClass.bits (IndicSyllabicCategory.ofNat · == value)
  (withScripts (viramaScripts ++ stackerScripts) &&& category .Consonant) ||| (withScripts stackerScripts &&& category .Vowel_Independent)

private def extenders : Nat := without (Gen.graphemeClusterBreakOfClass.bits fun n => [GraphemeClusterBreak.Extend, .ZWJ].contains (.ofNat n)) (linkers ||| consonants)

/-- spec 061 FR1, FR4: UAX #44 §5.3.1/prose-3 to §5.3.1/prose-17, the derivation of Indic_Conjunct_Break, of every code point: with the two Balinese vowels that are consonants there, and U+200C, which has none. [UAX #44: 5.3.1/prose-3/1, 2, prose-4, prose-5/1, 2, prose-6, prose-8, prose-9, prose-10, prose-11, prose-12, prose-13, prose-14, prose-15, prose-16] -/
theorem conjunct_breaks_are_derived :
    (let has (value : IndicConjunctBreak) := having Gen.indicConjunctBreakOfClass fun n => IndicConjunctBreak.ofNat n == value
     has .Linker = reference.classesTable.within linkers ∧ has .Consonant = Nat.lor (reference.classesTable.within consonants) (points [0x1B0B, 0x1B0C]) ∧ has .Extend = less (reference.classesTable.within extenders) (points [0x200C])) ∧
    (Gen.scriptExtensionsOfClass.size ≤ setsOfScripts.length + 1 ∨ Gen.scriptExtensionsOfClass.bits (fun n => setsOfScripts.length < n) = 0) ∧
    [0x1B0B, 0x1B0C, 0x200C, 0x94D, 0x915, 0x93C, 0x1780, 0x17D2, 0x41].map reference.indicConjunctBreak = [.Consonant, .Consonant, .None, .Linker, .Consonant, .Extend, .Consonant, .Linker, .None] := by
  decide +kernel

/-! ## Emoji (§5.3) -/

/-- spec 061 FR10: UAX #44 §5.3/table-1, the rows of `emoji-data.txt`, and UTS #51 annex-a/table-1: every emoji is pictographic but for the digits, two signs, the regional indicators and the modifiers, which are components; and 99 components are no emoji, as U+200D and U+FE0F. [UTS #51: 1.4.1/prose-3, prose-6; 1.4.4/prose-5, prose-6/1; 2.4.1/requirement-1/4; annex-a/prose-3; explains: 1.4.4/prose-6/2; UAX #44: 5.3/table-1] -/
theorem emoji_properties :
    less (havingOne Gen.isEmojiOfClass) (havingOne Gen.isExtendedPictographicOfClass) = ranges [(0x23, 0x23), (0x2A, 0x2A), (0x30, 0x39), (0x1F1E6, 0x1F1FF), (0x1F3FB, 0x1F3FF)] ∧
    less (less (havingOne Gen.isEmojiOfClass) (havingOne Gen.isExtendedPictographicOfClass)) (havingOne Gen.isEmojiComponentOfClass) = 0 ∧
    less (havingOne Gen.isEmojiComponentOfClass) (havingOne Gen.isEmojiOfClass) = ranges [(0x200D, 0x200D), (0x20E3, 0x20E3), (0xFE0F, 0xFE0F), (0xE0020, 0xE007F)] ∧
    less (havingOne Gen.isEmojiPresentationOfClass) (havingOne Gen.isEmojiOfClass) = 0 ∧ less (havingOne Gen.isEmojiModifierBaseOfClass) (havingOne Gen.isEmojiOfClass) = 0 ∧
    ["Emoji", "Extended_Pictographic", "Emoji_Component", "Emoji_Modifier_Base"].map (fun name => [0x1F600, 0x23, 0x200D, 0x1F44B, 0x61].map fun c => (property? name).map (·.value reference c)) =
      [[true, true, false, true, false], [true, false, false, true, false], [false, true, true, false, false], [false, false, false, true, false]].map (·.map fun b => some (.binary b)) := by
  decide +kernel

/-! ## What doesn't change (§5.10.1), and Age (§5.14) -/

/-- What of each code point 17.0.0 has another value for than 18.0.0, each as a bit. -/
private def changed (t : Table) (bits : Nat) : Nat :=
  (List.range bits).foldl (fun all i => Nat.lor all (Nat.xor (v17_0_0.classesTable.within (t.bits (·.testBit i))) (v18_0_0.classesTable.within (t.bits (·.testBit i))))) 0

/-- What 17.0.0 had not assigned. -/
private def unassignedBefore : Nat := v17_0_0.classesTable.within (Gen.ageOfClass.bits fun n => Age.ofNat n == .Unassigned)

/-- spec 061 FR1: UAX #44 §5.10.1/prose-3, §5.10.1/table-1 and §5.10.1/requirement-1, from 17.0.0 to 18.0.0: the noncharacters, and the characters of syntax and of its white space, are the same; the age and the combining class of a code point are others only where 17.0.0 had not assigned it. That decompositions stay is `agrees` of
`Unicode.Normalization.Versions`. [UAX #44: 5.10.1/prose-3/3, requirement-1/1 to 3; explains: 5.10.1/prose-3/1, 2] -/
theorem immutable_properties :
    [Gen.isNoncharacterCodePointOfClass, Gen.isPatternSyntaxOfClass, Gen.isPatternWhiteSpaceOfClass].all (fun t => changed t 1 == 0) = true ∧ less (changed Gen.ageOfClass 5) unassignedBefore = 0 := by
  decide +kernel

/-- spec 061 FR1, FR2: UAX #44 §5.10.1/requirement-1 and §5.7.4/prose-5, the same of combining classes. [UAX #44: 5.7.4/prose-5/1; 5.10.1/requirement-1/1 to 3; explains: 5.7.4/prose-5/2] -/
theorem immutable_combining_classes : less (changed Gen.canonicalCombiningClassOfClass 8) unassignedBefore = 0 ∧ [0x301, 0x10EFA].map v17_0_0.canonicalCombiningClass = [0x301, 0x10EFA].map v18_0_0.canonicalCombiningClass := by decide +kernel

/-- spec 061 FR1, FR12: UAX #44 §5.10.1/requirement-2 and §5.10.1/table-2: what has one of the four properties of identifiers in 17.0.0 has it in 18.0.0. [UAX #44: 5.10.1/requirement-2/1, 3 to 5; explains: 5.10.1/requirement-2/2] -/
theorem properties_locked_to_yes :
    [Gen.isIdStartOfClass, Gen.isIdContinueOfClass, Gen.isXidStartOfClass, Gen.isXidContinueOfClass].all (fun t => less (v17_0_0.classesTable.within (t.bits (Nat.beq · 1))) (v18_0_0.classesTable.within (t.bits (Nat.beq · 1))) == 0) = true := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.10.1/requirement-3: the values of General_Category are the thirty of the table and the eight groups in both versions, and each code point has one of the thirty. [UAX #44: 5.10.1/requirement-3/1, 2; explains: 5.10.1/requirement-3/3, 4] -/
theorem values_of_general_category :
    (∀ (db : Database) (c : Nat), (db.generalCategory c).members = [db.generalCategory c]) ∧ ((Named.all (α := GeneralCategory)).filter fun (value, _) => value.members == [value]).length = 30 := by
  refine ⟨fun db c => ?_, by decide +kernel⟩
  have hn : Gen.generalCategoryOfClass.bits (fun n => !((GeneralCategory.ofNat n).members == [.ofNat n])) = 0 := by decide +kernel
  have hs : Gen.generalCategoryOfClass.isShaped = true ∧ Gen.generalCategoryOfClass.half = 4096 := by decide +kernel
  have hk : db.classOf c < 2 * 4096 := Nat.mod_lt _ (by decide)
  have := Table.testBit_bits hs.1 (fun n => !((GeneralCategory.ofNat n).members == [.ofNat n])) (db.classOf c)
  rw [hn, Nat.zero_testBit, hs.2, decide_eq_true hk, Bool.true_and, eq_comm, Bool.not_eq_false', beq_iff_eq] at this
  exact this

/-- spec 061 FR1: UAX #44 §5.14/prose-1 to §5.14/prose-4: the signs of the euro and of the rupee; the names of an age, and those of the value of a code point that has none. [UAX #44: 5.14/prose-1/2, prose-2, prose-3/1, prose-4/1; explains: 5.14/prose-1/1, prose-3/2, 3, prose-4/2] -/
theorem ages :
    (reference.age 0x20AC, reference.age 0x20B9) = (.V2_1, .V6_0) ∧ [Age.V2_1, .V6_0, .Unassigned].map Named.names = [["2.1", "V2_1"], ["6.0", "V6_0"], ["NA", "Unassigned"]] ∧
    having Gen.ageOfClass (fun n => Age.ofNat n == .Unassigned) = less free (havingOne Gen.isNoncharacterCodePointOfClass) := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.14/prose-7: surrogates have the age 2.0, and private code points and noncharacters that of the first plane, 1.1, or of the others, 2.0, but for the 32 from U+FDD0 to U+FDEF, which have 3.1 (`uax44-slips`). [UAX #44: 5.14/prose-7/1 to 3] -/
theorem ages_of_special_code_points :
    (let has (value : Age) := having Gen.ageOfClass fun n => Age.ofNat n == value
     let special := Nat.lor (havingCategory [.Co]) (havingOne Gen.isNoncharacterCodePointOfClass)
     Nat.land (havingCategory [.Cs]) (has .V2_0) = havingCategory [.Cs] ∧ Nat.land special (has .V1_1) = ranges [(0xE000, 0xF8FF), (0xFFFE, 0xFFFF)] ∧ Nat.land special (has .V3_1) = range 0xFDD0 0xFDEF ∧
      Nat.lor (Nat.land special (has .V1_1)) (Nat.lor (Nat.land special (has .V3_1)) (Nat.land special (has .V2_0))) = special) := by
  decide +kernel

/-- spec 061 FR1, FR12: UAX #44 §5.14/prose-9: what was assigned in 3.0 is what has this age or an older one: a letter of 1.1, one of 3.0, and not the euro's neighbor of 6.0. What isn't assigned was there in no version. [UAX #44: 5.14/prose-9/2, 3] -/
theorem assigned_in_a_version :
    [0x41, 0x20AC, 0x1780, 0x20B9, 0x378].map (fun c => (reference.age c, reference.wasAssignedIn .V3_0 c)) = [(.V1_1, true), (.V2_1, true), (.V3_0, true), (.V6_0, false), (.Unassigned, false)] ∧ reference.wasAssignedIn .Unassigned 0x378 = false ∧
    (Named.all (α := Age)).map (fun (a, _) => a.ctorIdx) = List.range 30 := by
  decide +kernel

end Unicode.DerivedPropertiesTest
