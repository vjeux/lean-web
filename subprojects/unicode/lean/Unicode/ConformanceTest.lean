import Unicode.Casing.Text
import Unicode.Combination
import Unicode.Normalization.Equivalence
import Unicode.Normalization.Kinds
import Unicode.Normalization.Pairs
import Unicode.Properties.PointSets

/-!
# Chapter 3 of the Unicode Standard by its sentences

Examples for the conformance clauses and definitions of the chapter that no other module has one for, and what its sentences say of whole kinds of characters, held against every code point. The answers are the text's: they were written before any program had run on them (spec 006 DEC-27). The normalization of texts is in `Unicode.NormalizationTest`, case in
`Unicode.CasingTest`, and encoding forms in `Unicode.EncodingTest`.
-/

namespace Unicode.ConformanceTest

open Database PointSets

/-! ## Code points and characters (§3.2, §3.4) -/

/-- The code points with a type by D10a. -/
private def withType (type : CodePointType) (from' count : Nat) : Bool := (List.range count).all fun i => reference.codePointType (from' + i) == type

/-- spec 061 FR1: D10a, D14, D15, D49, D71 and D73, §3.4/prose-10, §3.4/prose-41, §3.4/prose-44 and §3.5.10/prose-1: one code point of each of the seven classes, in their order, and the ends of those that are ranges, of every code point. [Unicode Standard: 3.2.1/requirement-2; 3.4/prose-10, prose-41/1, 2, prose-44/1, 2; 3.5.10/prose-1] -/
theorem types_of_code_points :
    [0x41, 0xAD, 0x9, 0xE000, 0xD800, 0xFFFE, 0x378].map reference.codePointType = [.graphic, .format, .control, .privateUse, .surrogate, .noncharacter, .reserved] ∧
    havingCategory [.Co] = ranges [(0xE000, 0xF8FF), (0xF0000, 0xFFFFD), (0x100000, 0x10FFFD)] ∧ havingCategory [.Cs] = range 0xD800 0xDFFF ∧
    havingOne Gen.isNoncharacterCodePointOfClass = Nat.lor (range 0xFDD0 0xFDEF) (ranges ((List.range 17).map fun n => (0x10000 * n + 0xFFFE, 0x10000 * n + 0xFFFF))) ∧
    -- A noncharacter is never assigned to a character, and is not reserved for one.
    less (havingOne Gen.isNoncharacterCodePointOfClass) free = 0 := by
  decide +kernel

/-- spec 061 FR1: C1, C2 and C3, §3.2.1/requirement-1, §3.2.1/requirement-2, §3.2.1/requirement-4, §3.2.1/requirement-5, and §3.1/requirement-2: a surrogate, a noncharacter and a code point that isn't assigned are none of the kinds of characters; but each has a value of every property: the default one. [Unicode Standard: 3.1/requirement-2/3; 3.2.1/requirement-1, requirement-2, requirement-4, requirement-5/1; 3.2.3/requirement-2/1, 3, 4; 3.5.1/prose-11; 3.5.3/requirement-1; explains: 3.1/requirement-2/4; 3.2.1/requirement-5/2] -/
theorem no_characters :
    [0xD800, 0xDFFF, 0xFFFE, 0xFDD0, 0x378].map (fun c => (reference.isGraphic c, reference.isBase c, reference.isCombining c, reference.isVariationBase c, reference.isGraphemeBase c)) = .replicate 5 (false, false, false, false, false) ∧
    [0xD800, 0xFFFE, 0x378].map (fun c => (reference.canonicalCombiningClass c, reference.decompositionMapping c, reference.script c, reference.uppercaseMapping c)) = [(0, [0xD800], .Unknown, [0xD800]), (0, [0xFFFE], .Unknown, [0xFFFE]), (0, [0x378], .Unknown, [0x378])] := by
  decide +kernel

/-- spec 061 FR2, FR8: C7 and §3.2.3/requirement-2, its second sentence: what changes nothing of the interpretation doesn't take a noncharacter, a surrogate, a code point without a character or one for private use out of a text, or put U+FFFD in its place: no form and no case does. [Unicode Standard: 3.1/requirement-2/1, 2; 3.2.3/requirement-2/2; 3.4/requirement-7; 3.11.3/prose-1/1 to 3] -/
theorem nothing_is_taken_out :
    (let text := [0x41, 0xFFFE, 0xD800, 0x378, 0xE000]
     [Form.nfc, .nfd, .nfkc, .nfkd].map (reference.normalize · text) = .replicate 4 text ∧ reference.toLowercase text = 0x61 :: text.tail ∧ reference.toUppercase text = text ∧ reference.toCasefold text = 0x61 :: text.tail) := by
  decide +kernel

/-- spec 061 FR2: C6 and C7, §3.2.2/requirement-4, §3.2.2/requirement-6 and §3.2.3/requirement-1: a letter with a ring, the letter and the ring, and U+212B are one text: each form of NFC and NFD gives the same of them, and they aren't the same as the letter alone. [Unicode Standard: 3.2.2/requirement-4, requirement-6/1; 3.2.3/requirement-1] -/
theorem equivalent_sequences :
    (let all := [[0xC5], [0x41, 0x30A], [0x212B]]
     all.all (fun a => all.all fun b => reference.areEquivalent false a b && [Form.nfc, .nfd, .nfkc, .nfkd].all fun f => reference.normalize f a == reference.normalize f b) = true) ∧ reference.areEquivalent false [0xC5] [0x41] = false ∧ reference.areEquivalent false [0x41] [0x391] = false := by
  decide +kernel

/-! ## Blocks (§3.4) and deprecated characters -/

/-- The first code point of each column of sixteen. -/
private def columns : Nat := Nat.div (Nat.sub (Nat.pow 2 codePoints) 1) 0xFFFF

/-- spec 061 FR1: D10b, §3.4/prose-16 to §3.4/prose-24, §3.4/prose-27 and §3.4/prose-29: each code point has one block, and the sixteen of each column the same one: each bit of the number of a block is that of the first code point of the column for all of them. A code point in none has No_Block; and the ends of the first two blocks. [Unicode Standard: 3.4/prose-16, prose-17, prose-19/1, 2, prose-24, prose-27/1, 3, prose-29/1, 2; explains: 3.4/prose-27/2] -/
theorem blocks :
    ((List.range 9).all fun i => let set := Nat.mod (having Gen.blockOfClass (·.testBit i)) (Nat.pow 2 codePoints); Nat.beq set (Nat.mul (Nat.land set columns) 0xFFFF)) = true ∧ (Named.all (α := Block)).length ≤ 2 ^ 9 ∧
    [0, 0x7F, 0x80, 0xFF, 0x100].map reference.block = [.Basic_Latin, .Basic_Latin, .Latin_1_Supplement, .Latin_1_Supplement, .Latin_Extended_A] ∧
    [0x1FFFE, 0x1FFFF, 0x2FE0].map reference.block = [.No_Block, .No_Block, .No_Block] ∧ (Named.names Block.Basic_Latin).contains "Basic_Latin" = true := by
  decide +kernel

/-- spec 061 FR1: §3.4/prose-22 and §3.4/prose-23: every character is in some block, and of the noncharacters those at the end of the planes 1 to 14 are in none. -/
theorem code_points_without_a_block :
    (let none' := having Gen.blockOfClass fun n => Block.ofNat n == .No_Block
     less none' free = 0 ∧ Nat.land none' (havingOne Gen.isNoncharacterCodePointOfClass) = ranges ((List.range 14).map fun n => (0x10000 * n + 0x1FFFE, 0x10000 * n + 0x1FFFF))) := by
  decide +kernel

/-- spec 061 FR1, FR12: §3.4/prose-25, §3.4/prose-26 and §3.4/prose-28: the name of a block is found in capitals, with an underscore or a space; that no other block has it, also when only what loose matching looks at counts, is `names_are_unique`, which says it of the values of every property. [Unicode Standard: 3.4/prose-26/1 to 3, prose-28/1 to 3] -/
theorem names_of_blocks :
    ["BASIC LATIN", "Basic_Latin", "basic-latin", "Basic Latin"].map (Named.ofLooseName? Block) = .replicate 4 (some .Basic_Latin) ∧
    (property? "Block").map (·.values) = some ((Named.all (α := Block)).map (·.2)) := by
  decide +kernel

/-- spec 061 FR1: D13, §3.4/prose-38 and §3.4/prose-40: characters whose use is discouraged have the property; a letter next to one hasn't. [Unicode Standard: 3.4/prose-38, prose-40/2; explains: 3.4/prose-40/1] -/
theorem deprecated_characters : [0x149, 0x673, 0x17A3, 0x206A, 0x2329, 0xE0001, 0x14A, 0x41].map reference.isDeprecated = [true, true, true, true, true, true, false, false] := by decide +kernel

/-! ## Properties (§3.5) -/

/-- spec 061 FR1: D19 to D31, D46 to D48, §3.5.1 to §3.5.5, §3.5.8 and §3.5.9: a property by its name, with its value for a character and for a code point that has none: an enumerated one, a Boolean one, a number, a mapping to text, and a set. [Unicode Standard: 3.2.2/requirement-1; 3.5.1/prose-11, requirement-1/2, 3; 3.5.4/prose-1, prose-4, prose-7, prose-9, requirement-5/2; 3.5.9/prose-9/2; explains: 3.5.1/requirement-1/1; 3.5.4/requirement-5/1] -/
theorem properties_and_values :
    (let value (name : String) (c : Nat) : Option PropertyValue := (property? name).map (·.value reference c)
     [0x41, 0x378].map (value "General_Category") = [some (.named GeneralCategory.Lu.ctorIdx), some (.named GeneralCategory.Cn.ctorIdx)] ∧ [0x41, 0x378].map (value "Uppercase") = [some (.binary true), some (.binary false)] ∧
      [0x35, 0x378].map (value "Numeric_Value") = [some (.number (some 5)), some (.number none)] ∧ [0xDF, 0x378].map (value "Uppercase_Mapping") = [some (.points (some [0x53, 0x53])), some (.points (some [0x378]))] ∧
      [0x41, 0x378].map (value "Script_Extensions") = [some (.set [Script.Latin.ctorIdx]), some (.set [Script.Unknown.ctorIdx])]) ∧
    ((property? "gc").map (·.names), (property? "General_Category").map (·.names)) = (some ["gc", "General_Category"], some ["gc", "General_Category"]) ∧ (Named.names GeneralCategory.Sc, Named.ofName? GeneralCategory "Currency_Symbol") = (["Sc", "Currency_Symbol"], some .Sc) := by
  decide +kernel

/-- spec 061 FR1: D26, §3.5.3/prose-1, §3.5.3/prose-4, §3.5.3/prose-5, §3.5.3/requirement-1, §3.5.3/requirement-2 and §3.5.3/requirement-6: a default that isn't the same everywhere, in a Hebrew block, an Arabic one and elsewhere; one that is, for lines; that of a mapping; and the one of Script_Extensions, which is the value of Script, of every code point that no line
lists. [Unicode Standard: 3.5.3/requirement-1, prose-1/1 to 3, prose-3, prose-4/1, 2, prose-5, requirement-6/1, 2; explains: 3.5.3/prose-1/4] -/
theorem default_values :
    [0x5FF, 0x74B, 0x378].map reference.bidiClass = [.R, .AL, .L] ∧ reference.lineBreak 0x378 = .XX ∧ reference.lowercaseMapping 0x378 = [0x378] ∧
    ((List.range 8192).all fun k => match Class.scriptExtensions k with | [one] => one == Class.script k || Class.script k == .Common || Class.script k == .Inherited | _ => true) = true ∧ [0x378, 0x41, 0x1CF5].map reference.scriptExtensions = [[.Unknown], [.Latin], [.Bengali]] := by
  decide +kernel

/-! ## Combination (§3.6) -/

/-- spec 061 FR2: D50 to D55 by General_Category, §3.6.1/prose-1 to §3.6.1/prose-7, §3.6.1/prose-12, §3.6.1/prose-13, §3.6.1/prose-15, §3.6.1/prose-19 to §3.6.1/prose-23 and §3.6.1/requirement-1: a code point of each of the thirty categories, in the order of UAX #44's table: which of them are graphic, a base, and marks of which kind. [Unicode Standard: 3.6.1/prose-1, prose-2, prose-5, prose-6/2, prose-7, prose-12, prose-13, prose-15, prose-19, prose-21, prose-23; explains: 3.6.1/prose-6/1] -/
theorem kinds_by_category :
    (let all := [0x41, 0x61, 0x1C5, 0x2B0, 0xAA, 0x300, 0x903, 0x488, 0x30, 0x2160, 0xB2, 0x5F, 0x2D, 0x28, 0x29, 0xAB, 0xBB, 0x21, 0x2B, 0x24, 0x5E, 0xA6, 0x20, 0x2028, 0x2029, 0x0, 0xAD, 0xD800, 0xE000, 0x378]
     all.map reference.generalCategory = [.Lu, .Ll, .Lt, .Lm, .Lo, .Mn, .Mc, .Me, .Nd, .Nl, .No, .Pc, .Pd, .Ps, .Pe, .Pi, .Pf, .Po, .Sm, .Sc, .Sk, .So, .Zs, .Zl, .Zp, .Cc, .Cf, .Cs, .Co, .Cn] ∧
      all.map (reference.isGraphic ·) = .replicate 23 true ++ .replicate 5 false ++ [true, false] ∧ all.map (reference.isBase ·) = .replicate 5 true ++ .replicate 3 false ++ .replicate 15 true ++ .replicate 5 false ++ [true, false] ∧
      (all.filter reference.isCombining, all.filter reference.isNonspacing, all.filter reference.isEnclosing, all.filter reference.isSpacing) = ([0x300, 0x903, 0x488], [0x300, 0x488], [0x488], [0x903])) := by
  decide +kernel

/-- spec 061 FR2: §3.6.1/prose-14, §3.11.2/requirement-1, §3.11.4/prose-2, §3.11.4/prose-4 and §3.11.4/table-1, of every code point: only marks have a class above 0; some of these take room, and none encloses; some marks of each kind have 0, and so have all that are no marks; and a character of each row of the table. [Unicode Standard: 3.6.1/prose-14; 3.11.2/prose-3/2, requirement-1/1 to 4; 3.11.4/prose-1, prose-2/1 to 3, prose-3, prose-4/1 to 4, table-1] -/
theorem starters_and_marks :
    (let above := having Gen.canonicalCombiningClassOfClass (!Nat.beq · 0)
     less above (havingCategory [.Mn, .Mc]) = 0 ∧ Nat.land above (havingCategory [.Mc]) ≠ 0 ∧ less (havingCategory [.Mn]) above ≠ 0 ∧ less (havingCategory [.Mc]) above ≠ 0 ∧ Nat.land above (havingCategory [.Me]) = 0) ∧
    [0x34F, 0x300, 0x903, 0x302E, 0x488].map (fun c => (reference.generalCategory c, reference.isStarter c)) = [(.Mn, true), (.Mn, false), (.Mc, true), (.Mc, false), (.Me, true)] ∧ [0xFFFE, 0x378, 0x9, 0xAD, 0xE000].map reference.isStarter = .replicate 5 true := by
  decide +kernel

/-- spec 061 FR2: D51a, D56a, D58 and D59, §3.6.1/prose-9, §3.6.1/prose-28, §3.6.3/prose-1, §3.6.3/prose-4, §3.6.4/prose-41 and §3.6.4/prose-42: a syllable of two jamo is an extended base and a grapheme base, and a tone mark behind it applies to all of it; for D56 the mark has the vowel alone; a mark is a grapheme extender and no base. [Unicode Standard: 3.6.1/prose-9, prose-28; 3.6.3/prose-1, prose-4; 3.6.4/prose-41/1 to 3, prose-42] -/
theorem syllables_as_bases :
    (reference.baseAtStart true [0x1100, 0x1161, 0x302F], reference.baseAtStart false [0x1100, 0x1161, 0x302F], reference.baseAtStart true [0x61, 0x302F], reference.baseAtStart true [0x302F]) = (2, 1, 1, 0) ∧
    (reference.combiningSequences [0x1100, 0x1161, 0x302F] (isExtended := true), reference.combiningSequences [0x1100, 0x1161, 0x302F]) = ([⟨0, 2, 1⟩], [⟨1, 1, 1⟩]) ∧
    [[0x1100, 0x1161], [0x61], [0x300], [0x61, 0x62]].map reference.isGraphemeBaseSequence = [true, true, false, false] ∧ [0x300, 0x61].map reference.isGraphemeExtender = [true, false] := by
  decide +kernel

/-- spec 061 FR2: D61a and P1, §3.6.1/prose-17, §3.6.1/requirement-2, §3.6.4/prose-3, §3.6.4/prose-4, §3.6.4/prose-12 and §3.6.4/requirement-2: a mark depends on the base before it, also over another mark and a joiner; not on one behind it, and not over a letter joiner that is no mark, a tab or a word joiner. [Unicode Standard: 3.6.1/prose-17/1, 2, requirement-2/1; 3.6.4/prose-3, prose-4, requirement-2/1, prose-12; explains: 3.6.1/requirement-2/2] -/
theorem bases_of_marks :
    ([0x61, 0x200D, 0x300, 0x301, 0x62].zipIdx.map fun (_, i) => reference.baseOf? [0x61, 0x200D, 0x300, 0x301, 0x62] i) = [none, none, some 0, some 0, none] ∧
    [[0x300, 0x61], [0x9, 0x300], [0x61, 0x200F, 0x300], [0x61, 0x2060, 0x300], [0x61, 0x200C, 0x300]].map (fun t => reference.baseOf? t (if t.length = 2 && t.head? = some 0x300 then 0 else t.length - 1)) = [none, none, none, none, some 0] := by
  decide +kernel

/-- spec 061 FR2: P5, §3.6.4/prose-30, §3.6.4/requirement-7 and §3.6.4/requirement-8: a mark above and one below can be exchanged, and with U+034F between them they can't. [Unicode Standard: 3.6.4/requirement-7/1, 2, requirement-8/1, prose-30/1] -/
theorem marks_in_another_order :
    reference.areEquivalent false [0x61, 0x308, 0x323] [0x61, 0x323, 0x308] = true ∧ reference.areEquivalent false [0x61, 0x308, 0x34F, 0x323] [0x61, 0x323, 0x34F, 0x308] = false ∧ reference.normalize .nfd [0x61, 0x308, 0x34F, 0x323] = [0x61, 0x308, 0x34F, 0x323] := by
  decide +kernel

/-- spec 061 FR2: D57a to D57f, §3.6.2/prose-1, §3.6.2/prose-3 to §3.6.2/prose-8, §3.6.2/prose-12, §3.6.2/prose-15 to §3.6.2/prose-17, §3.6.2/requirement-1, §3.6.2/requirement-3 and §3.6.2/requirement-7: each of the four conditions of a variation base with a character that misses only it; two sequences that are in the lists, and two that aren't, one of which 18.0.0 could
get later. [Unicode Standard: 3.6.2/prose-4, prose-5, prose-6, prose-7, prose-8, requirement-1/2, prose-12, prose-15/2, prose-16, prose-17, requirement-3, requirement-7/2] -/
theorem variation_bases :
    -- A selector; a mark that is moved; a letter that is taken apart; a mark that is composed with what is before it; and a letter and a mark that keep all of them.
    [0xFE00, 0x300, 0xC5, 0x9BE, 0x41, 0x1031].map (reference.isVariationBase ·) = [false, false, false, false, true, true] ∧
    [0xFE00, 0x300, 0xC5, 0x9BE].map (fun c => (reference.isVariationSelector c, reference.isStarter c, reference.nfdQuickCheck c, reference.nfcQuickCheck c)) = [(true, true, .Yes, .Yes), (false, false, .Yes, .Maybe), (false, true, .No, .Yes), (false, true, .Yes, .Maybe)] ∧
    [(0x30, 0xFE00), (0x23, 0xFE0F), (0x41, 0xFE00), (0x30, 0xFE05), (0xC5, 0xFE00)].map (fun (c, s) => (reference.isVariationSequence c s, (reference.assignedVariation? c s).isSome)) = [(true, true), (true, true), (true, false), (true, false), (false, false)] := by
  decide +kernel

/-- spec 061 FR2: §3.6.1/prose-26, §3.6.1/prose-27, §3.6.1/prose-30 and §3.6.1/prose-31: the example of the text, a c with three marks before an a, is one sequence of four; a word joiner, an invisible plus and a soft hyphen interrupt one; and marks at the start, behind a control and behind a format character are a defective one. [Unicode Standard: 3.6.1/requirement-2/1, prose-25, prose-26/1, 2, prose-27/1, 2, prose-30, prose-31/1; explains: 3.6.1/prose-31/2, 3] -/
theorem sequences_that_are_interrupted :
    reference.combiningSequences [0x63, 0x323, 0x30C, 0x301, 0x61] = [⟨0, 1, 3⟩] ∧ [0x2060, 0x2064, 0xAD].map (fun c => reference.combiningSequences [0x61, 0x323, c, 0x301]) = .replicate 3 [⟨0, 1, 1⟩, ⟨3, 0, 1⟩] ∧
    [[0x301, 0x302], [0xD, 0x301], [0x200F, 0x301], [0x61, 0x301]].map (fun t => (reference.combiningSequences t).map (·.isDefective)) = [[true], [true], [true], [false]] := by
  decide +kernel

/-- spec 061 FR2: §3.6.2/prose-9, one of each type that it names: a control code, a format character, an accent, a dependent vowel of Bengali, a virama, a medial vowel of Hangul and a composite; and a dependent vowel of Devanagari that can be one, for it says "some". [Unicode Standard: 3.6.2/requirement-1/1, prose-9] -/
theorem no_variation_bases : [0x9, 0xAD, 0x301, 0x9BE, 0x94D, 0x1161, 0xE9, 0x93F].map (reference.isVariationBase ·) = .replicate 7 false ++ [true] := by decide +kernel

/-- spec 061 FR2: §3.6.2/prose-14: a variation sequence that is a whole combining sequence, one in front of a keycap, and two in one sequence, the second of which has a mark as its base: all of them are in the lists, and none of the selectors is misplaced. [Unicode Standard: 3.6.2/prose-14/1 to 4] -/
theorem variation_sequences_in_longer_ones :
    [[0x30, 0xFE00], [0x30, 0xFE00, 0x20E3], [0x1000, 0xFE00, 0x1031, 0xFE00]].map (reference.combiningSequences ·) = [[⟨0, 1, 1⟩], [⟨0, 1, 2⟩], [⟨0, 1, 3⟩]] ∧
    [(0x30, 0xFE00), (0x1000, 0xFE00), (0x1031, 0xFE00)].all (fun (c, s) => reference.isVariationSequence c s && (reference.assignedVariation? c s).isSome) = true ∧ reference.misplacedSelectors [0x1000, 0xFE00, 0x1031, 0xFE00] = [] := by
  decide +kernel

/-! ## Decomposition and equivalence (§3.7, §3.11) -/

/-- spec 061 FR2: D62 to D70, §3.7/prose-1 to §3.7/prose-3, §3.7/prose-6, §3.7.1 and §3.7.2: U+FB01 has a compatibility mapping, U+1E69 a canonical one that is applied again, and U+1E9B both, one after the other; the letter U+017F with two dots is equivalent to another one by the compatibility mappings alone. [Unicode Standard: 3.7/prose-1, prose-2/1 to 3, prose-3, prose-6/1, 2; 3.7.1/prose-1, requirement-1/1, prose-10; 3.7.2/prose-1, requirement-1/1, prose-5] -/
theorem decompositions :
    (reference.mapping? false 0xFB01, reference.mapping? true 0xFB01, reference.mapping? false 0x1E69) = (none, some [0x66, 0x69], some [0x1E63, 0x307]) ∧
    [0xFB01, 0x1E69, 0x1E9B, 0x61].map (fun c => (reference.decomposition false [c], reference.decomposition true [c])) = [([0xFB01], [0x66, 0x69]), ([0x73, 0x323, 0x307], [0x73, 0x323, 0x307]), ([0x17F, 0x307], [0x73, 0x307]), ([0x61], [0x61])] ∧
    (reference.areEquivalent true [0x1E9B] [0x1E61], reference.areEquivalent false [0x1E9B] [0x1E61], reference.areEquivalent false [0x1E69] [0x1E61, 0x323], reference.areEquivalent true [0x1E69] [0x1E61, 0x323]) = (true, false, true, true) ∧
    [0xFB01, 0x1E69, 0x1E9B, 0x61].map (fun c => (reference.isDecomposable c, reference.isCanonicalDecomposable c, reference.isCompatibilityDecomposable c)) = [(true, false, true), (true, true, false), (true, true, true), (false, false, false)] := by
  decide +kernel

/-- spec 061 FR2: §3.7.2/prose-6: canonically equivalent texts are compatibility equivalent too, and not the other way round: U+FB01 and its two letters. [Unicode Standard: 3.7.2/prose-6] -/
theorem compatible_and_not_canonical : reference.areEquivalent true [0xFB01] [0x66, 0x69] = true ∧ reference.areEquivalent false [0xFB01] [0x66, 0x69] = false := by decide +kernel

/-- spec 061 FR2: D104 to D109, §3.11.2/prose-2, §3.11.2/prose-3, §3.11.2/prose-5, §3.11.2/prose-12, §3.11.5/prose-1 to §3.11.5/prose-3: four marks in the order that their classes give: 1, 202, 220 and 230; two of one class, which stay; and marks of two letters, which aren't exchanged over the second one. [Unicode Standard: 3.11.2/prose-3/1, prose-5, prose-12] -/
theorem canonical_ordering :
    [0x334, 0x327, 0x323, 0x301].map reference.canonicalCombiningClass = [1, 202, 220, 230] ∧ reference.order [0x61, 0x301, 0x323, 0x327, 0x334] = [0x61, 0x334, 0x327, 0x323, 0x301] ∧
    reference.order [0x61, 0x301, 0x300] = [0x61, 0x301, 0x300] ∧ reference.order [0x61, 0x301, 0x62, 0x323] = [0x61, 0x301, 0x62, 0x323] ∧ [9, 10, 199, 200].map isFixedPosition = [false, true, true, false] := by
  decide +kernel

/-- spec 061 FR2: D110 to D114, §3.11.6/prose-1, §3.11.6/prose-2, §3.11.6/prose-12 to §3.11.6/prose-18: what a code point without a mapping has is itself, and that is no singleton; and of the four reasons why a character isn't composed one each: in the list, a singleton, a mark that is two, and a starter whose mapping begins with a mark. U+00C5 and a syllable are primary
composites. [Unicode Standard: 3.11.6/prose-1, prose-2/1 to 3, prose-12, prose-14, prose-15, prose-17] -/
theorem exclusions :
    [0x61, 0xE000, 0xFFFE, 0x378].map (fun c => (reference.decompositionMapping c, reference.isSingleton c)) = [([0x61], false), ([0xE000], false), ([0xFFFE], false), ([0x378], false)] ∧
    [0x958, 0x2126, 0x344, 0xF73, 0xC5, 0xAC00].map (fun c => (reference.isCompositionExclusion c, reference.isSingleton c, reference.isNonStarterDecomposition c, reference.isFullCompositionExclusion c, reference.isPrimaryComposite c)) =
      [(true, false, false, true, false), (false, true, false, true, false), (false, false, true, true, false), (false, false, true, true, false), (false, false, false, false, true), (false, false, false, false, true)] := by
  decide +kernel

/-- spec 061 FR2: D115 to D117, §3.11.6/prose-19 to §3.11.6/prose-28, R1 and R2: blocked by a starter between the two, by a mark of the same class and by one of a higher one, and not by one of a lower one, nor by nothing; and compositions over a mark, one after another with the same letter, and of two starters. [Unicode Standard: 3.11.6/prose-19/1 to 5, prose-23, prose-24, prose-25] -/
theorem blocked_and_composed :
    [[0x62], [0x300], [0x345], [0x323], []].map (reference.isBlocked · 0x301) = [true, true, true, false, false] ∧
    reference.compose [0x61, 0x323, 0x302] = [0x1EAD] ∧ reference.compose [0x61, 0x334, 0x301] = [0xE1, 0x334] ∧ reference.compose [0x61, 0x302, 0x301] = [0x1EA5] ∧ reference.compose [0x61, 0x300, 0x301] = [0xE0, 0x301] ∧ reference.compose [0x301, 0x61, 0x301] = [0x301, 0xE1] ∧
    reference.compose [0x1100, 0x1161, 0x11A8] = [0xAC01] := by
  decide +kernel

/-- spec 061 FR2: D108 and §3.11.5/table-1: the five pairs of the table with their classes: only the last one is reorderable. [Unicode Standard: 3.11.5/prose-1, table-1] -/
theorem pairs_by_table_3_15 :
    [(0x61, 0x301), (0x301, 0x61), (0x308, 0x301), (0x327, 0x301), (0x301, 0x327)].map (fun (a, b) => (reference.canonicalCombiningClass a, reference.canonicalCombiningClass b, reference.isReorderable a b)) =
      [(0, 230, false), (230, 0, false), (230, 230, false), (202, 230, false), (230, 202, true)] := by
  decide +kernel

/-- spec 061 FR2: §3.11.6/prose-3, §3.11.6/prose-9 and §3.11.6/prose-10, the three examples: the sign of ohms with its letter; U+0344, which is no starter and begins with none; and U+0F73, which is one and begins with none. [Unicode Standard: 3.11.6/prose-3, prose-5, prose-8, prose-9/1 to 3, prose-10/1 to 3] -/
theorem examples_of_decompositions :
    (reference.mapping? false 0x2126, reference.isSingleton 0x2126) = (some [0x3A9], true) ∧
    (reference.mapping? false 0x344, reference.isExpanding 0x344, reference.isStarter 0x344, reference.isStarter 0x308, reference.isNonStarterDecomposition 0x344) = (some [0x308, 0x301], true, false, false, true) ∧
    (reference.mapping? false 0xF73, reference.isExpanding 0xF73, reference.isStarter 0xF73, reference.isStarter 0xF71, reference.isNonStarterDecomposition 0xF73) = (some [0xF71, 0xF72], true, true, false, true) := by
  decide +kernel

/-- spec 061 FR2: §3.11.6/prose-22, §3.11.6/prose-27 and §3.11.6/prose-28: the z of the text with four marks: the first three have no composite with it, and the fourth isn't blocked by them and has one; and the two halves of a Bengali vowel, which are both starters. [Unicode Standard: 3.11.6/prose-21/1, 2, prose-22, prose-27/1 to 4, prose-28/1 to 4] -/
theorem compositions_over_marks :
    [0x335, 0x327, 0x324, 0x301].map (fun c => (reference.canonicalCombiningClass c, reference.composite? 0x7A c)) = [(1, none), (202, none), (220, none), (230, some 0x17A)] ∧ reference.isBlocked [0x335, 0x327, 0x324] 0x301 = false ∧
    reference.isNonBlockedPair [0x7A, 0x335, 0x327, 0x324, 0x301] = true ∧ reference.compose [0x7A, 0x335, 0x327, 0x324, 0x301] = [0x17A, 0x335, 0x327, 0x324] ∧
    [0x9C7, 0x9BE].map (fun c => (reference.generalCategory c, reference.isStarter c)) = [(.Mc, true), (.Mc, true)] ∧ reference.compose [0x995, 0x9C7, 0x9BE] = [0x995, 0x9CB] := by
  decide +kernel

/-! ## Korean syllables (§3.12) -/

/-- spec 061 FR2: D122 to D134, §3.12.1: a character of each of the five types; one that is none; and blocks of one or more of each part, of a syllable with more consonants, and with fillers. [Unicode Standard: 3.12.1/prose-2/1, prose-4, prose-6/1, prose-8/1, prose-10, prose-12/1, prose-14/1, prose-16, prose-18/1, prose-20/1, prose-22, prose-25, requirement-6, requirement-7] -/
theorem parts_of_syllables :
    [0x1100, 0x1161, 0x11A8, 0xAC00, 0xAC01, 0x61].map (fun c => (reference.isLeadingJamo c, reference.isVowelJamo c, reference.isTrailingJamo c, reference.isSyllable c)) =
      [(true, false, false, false), (false, true, false, false), (false, false, true, false), (false, false, false, true), (false, false, false, true), (false, false, false, false)] ∧
    (choseongFiller, jungseongFiller, reference.isLeadingJamo 0x115F, reference.isVowelJamo 0x1160) = (0x115F, 0x1160, true, true) ∧
    [[0x1100, 0x1161], [0x1100, 0x1100, 0x1161, 0x1161, 0x11A8, 0x11A8], [0xAC00, 0x11A8], [0xAC01], [0x115F, 0x1161], [0x1100, 0x1160]].map reference.isSyllableBlock = .replicate 6 true ∧ [[0x1161, 0x1100], [0x1100], [0x1161, 0x11A8], [0x1100, 0x11A8]].map reference.isSyllableBlock = .replicate 4 false := by
  decide +kernel

/-- spec 061 FR2: §3.12.2 and §3.12.3, by their blocks of numbers: the constants, the index and the three parts of U+D4DB, its mapping and its full decomposition, and back: from three jamo, from two, and from a syllable and a jamo; what is beyond the ranges has none. [Unicode Standard: 3.12.2/data-1, prose-11/1, 2, prose-12/1, 2, data-6, prose-13, data-7, prose-14; 3.12.3/prose-3/1, prose-6, data-2, prose-8/1, 2, data-4, prose-9, data-5; 3.12.4/data-4; 3.12.5/data-1, requirement-1/2 to 4, data-3; explains: 3.12.3/prose-3/2; 3.12.5/requirement-1/1, 5] -/
theorem arithmetic_of_syllables :
    [Hangul.SBase, Hangul.LBase, Hangul.VBase, Hangul.TBase, Hangul.LCount, Hangul.VCount, Hangul.TCount, Hangul.NCount, Hangul.SCount] = [0xAC00, 0x1100, 0x1161, 0x11A7, 19, 21, 28, 588, 11172] ∧ Hangul.index? 0xD4DB = some 10459 ∧
    [10459 / 588, 10459 % 588 / 28, 10459 % 28, 0x1100 + 17, 0x1161 + 16, 0x11A7 + 15] = [17, 16, 15, 0x1111, 0x1171, 0x11B6] ∧ Hangul.mapping? 0xD4DB = some [0xD4CC, 0x11B6] ∧ Hangul.decomposition? 0xD4DB = some [0x1111, 0x1171, 0x11B6] ∧ Hangul.decomposition? 0xD4CC = some [0x1111, 0x1171] ∧
    (Hangul.compose? 0x1111 0x1171, Hangul.compose? 0xD4CC 0x11B6, reference.compose [0x1111, 0x1171, 0x11B6]) = (some 0xD4CC, some 0xD4DB, [0xD4DB]) ∧
    [Hangul.index? 0xABFF, Hangul.index? 0xD7A4, Hangul.compose? 0x1113 0x1161, Hangul.compose? 0x1100 0x1176, Hangul.compose? 0xAC00 0x11A7, Hangul.compose? 0xAC00 0x11C3, Hangul.compose? 0xAC01 0x11A8] = .replicate 7 none ∧
    -- §3.12.3/prose-3: a letter or a mark between two jamo.
    (reference.compose [0x1100, 0x61, 0x1161], reference.compose [0xAC00, 0x300, 0x11A8]) = ([0x1100, 0x61, 0x1161], [0xAC00, 0x300, 0x11A8]) := by
  decide +kernel

/-! ## Case (§3.13) -/

/-- spec 061 FR8: D137 and table 3-17, its five contexts, each with a text that has it and one that hasn't: a final sigma; a mark above behind a letter with a soft dot, with a mark below between them and with one above; more above; before a dot; and behind a capital I. [Unicode Standard: 3.13.1/table-1, prose-13/1 to 4] -/
theorem contexts :
    [([0x391], []), ([], []), ([0x391], [0x391]), ([0x301, 0x391], [0x301]), ([0x391], [0x301, 0x391]), ([0x345], []), ([0x345, 0x391], []), ([0x391], [0x345])].map (fun (b, a) => reference.isFinalSigma b a) = [true, false, false, true, false, false, true, true] ∧
    [[0x69], [0x323, 0x69], [0x301, 0x69], [0x61], []].map reference.isAfterSoftDotted = [true, true, false, false, false] ∧ [[0x301], [0x323, 0x301], [0x61, 0x301], [0x323], []].map reference.isMoreAbove = [true, true, false, false, false] ∧
    [[0x307], [0x323, 0x307], [0x301, 0x307], [0x301], []].map reference.isBeforeDot = [true, true, false, false, false] ∧ [[0x49], [0x323, 0x49], [0x301, 0x49], [0x69], []].map reference.isAfterI = [true, true, false, false, false] := by
  decide +kernel

/-- spec 061 FR8: §3.13.1/prose-1, §3.13.3/prose-3 to §3.13.3/prose-9 and §3.13.3/requirement-2: a full mapping and a simple one of the same character, one that maps to itself, a folding to two letters and to one, a letter of Cherokee that is folded to its capital, and the folding for identifiers, which takes a soft hyphen out, maps a ligature and composes at the end. [Unicode Standard: 3.13.1/prose-1/1 to 3; 3.13.2/prose-3, prose-4, requirement-1/2; 3.13.3/requirement-2/1 to 5, prose-3, prose-5/1, 2, prose-7/2 to 4, prose-8] -/
theorem foldings :
    (reference.toUppercase [0xDF], reference.simpleMapping .upper 0xDF, reference.toUppercase [0x31]) = ([0x53, 0x53], 0xDF, [0x31]) ∧ (reference.toCasefold [0x1E9E], reference.simpleFolding 0x1E9E, reference.toCasefold [0x3A3, 0x3C2]) = ([0x73, 0x73], 0xDF, [0x3C3, 0x3C3]) ∧
    (reference.toCasefold [0xAB70], reference.toLowercase [0x13A0]) = ([0x13A0], [0xAB70]) ∧ reference.toNFKCCasefold [0x41, 0xAD, 0xFB01, 0x41, 0x30A] = [0x61, 0x66, 0x69, 0xE5] := by
  decide +kernel

/-- spec 061 FR8: D139 to D143, §3.13.4/prose-14 and §3.13.4/prose-22, with the texts that they name, and D144 to D147, §3.13.5/requirement-1, §3.13.5/requirement-2 and §3.13.5/requirement-4: U+00C5 and the small letter with a ring apart; U+1FC3, which has U+0345 in its decomposition; and U+3392, whose letters are folded once more. [Unicode Standard: 3.13.4/prose-14, prose-22; 3.13.5/requirement-1/1 to 4, requirement-2/1, 2, requirement-4; explains: 3.13.5/requirement-1/5] -/
theorem cases_and_matches :
    (reference.isCasefoldedText [0x68, 0x65, 0x69, 0x73, 0x73], reference.isCasefoldedText [0x68, 0x65, 0x69, 0xDF]) = (true, false) ∧ [[0x31, 0x32, 0x33], [0x61, 0x62, 0x63], [0x41, 0x31, 0x32]].map (reference.isCasedText fun t => [t]) = [false, true, true] ∧
    (reference.toCasefold [0xC5], reference.toCasefold [0x41, 0x30A]) = ([0xE5], [0x61, 0x30A]) ∧ [CaselessMatching.default, .canonical].map (reference.isCaselessMatch · [0xC5] [0x41, 0x30A]) = [false, true] ∧
    reference.isCaselessMatch .canonical [0x1FC3] [0x3B7, 0x345] = true ∧ [CaselessMatching.canonical, .compatibility, .identifier].map (reference.isCaselessMatch · [0x3392] [0x6D, 0x68, 0x7A]) = [false, true, true] ∧ reference.normalize .nfkd [0x3392] = [0x4D, 0x48, 0x7A] := by
  decide +kernel

end Unicode.ConformanceTest
