import Unicode.Database
import Unicode.Derived

/-!
# Test cases for the Character Database

What the files say of some code points, looked up by the kernel. `unicode/database` compares every property of every code point
with the database that Unicode publishes in XML. -/

namespace Unicode.DatabaseTest

/-- spec 061 FR7: two versions answer side by side. A character that only the later one has, some whose properties changed, and
one that changed in nothing. -/
theorem versions_answer_side_by_side :
    -- U+18E00, a Jurchen character of version 18.0.0.
    (v17_0_0.generalCategory 0x18E00, v17_0_0.script 0x18E00, v17_0_0.age 0x18E00) = (.Cn, .Unknown, .Unassigned) ∧
    (v18_0_0.generalCategory 0x18E00, v18_0_0.script 0x18E00, v18_0_0.age 0x18E00) = (.Lo, .Jurchen, .V18_0) ∧
    -- SOFT HYPHEN has the class of the hyphens from then on, and MIDDLE DOT that of the separators of numbers.
    (v17_0_0.lineBreak 0xAD, v18_0_0.lineBreak 0xAD) = (.BA, .HH) ∧ (v17_0_0.lineBreak 0xB7, v18_0_0.lineBreak 0xB7) = (.AI, .IS) ∧
    -- U+0277 got an uppercase letter.
    (v17_0_0.uppercaseMapping 0x277, v17_0_0.isChangesWhenUppercased 0x277) = ([0x277], false) ∧
    v18_0_0.uppercaseMapping 0x277 ≠ [0x277] ∧ v18_0_0.isChangesWhenUppercased 0x277 = true ∧
    v17_0_0.classOf 0x41 = v18_0_0.classOf 0x41 := by
  decide +kernel

/-- spec 061 FR1: code points that a file does not list have the values of its `@missing` lines and of UAX #44's table 4, which
are not the same in every block. -/
theorem values_that_no_line_has :
    -- Not assigned: in no block, in a Hebrew one, in an Arabic one, among the currency signs and among the ideographs.
    ([0x378, 0x5FF, 0x74B, 0x20C5, 0x2FFFD].map reference.generalCategory).all (· = .Cn) = true ∧
    [0x378, 0x5FF, 0x74B, 0x20CF, 0x2FFFD].map reference.bidiClass = [.L, .R, .AL, .ET, .L] ∧
    [0x378, 0x5FF, 0x74B, 0x20CF, 0x2FFFD].map reference.lineBreak = [.XX, .XX, .XX, .PR, .ID] ∧
    [0x378, 0x5FF, 0x74B, 0x20CF, 0x2FFFD].map reference.eastAsianWidth = [.N, .N, .N, .N, .W] ∧
    [0x378, 0x5FF, 0x74B, 0x20CF, 0x2FFFD].map reference.verticalOrientation = [.Rotated, .Rotated, .Rotated, .Rotated, .Upright] ∧
    (reference.block 0x2FFFD, reference.script 0x378, reference.numericValue 0x378) = (.No_Block, .Unknown, none) ∧
    (reference.isExtendedPictographic 0x1FAFF, reference.isExtendedPictographic 0x378) = (true, false) ∧
    (reference.uppercaseMapping 0x378, reference.bidiMirroringGlyph 0x378) = ([0x378], none) ∧
    -- A surrogate is a code point, and 110000 is none.
    (reference.generalCategory 0xD800, reference.generalCategory 0x110000) = (.Cs, .Cn) ∧
    (reference.lineBreak 0xD800, reference.lineBreak 0x110000, reference.idnaStatus 0x110000) = (.SG, .XX, .disallowed) := by
  decide +kernel

/-- spec 061 FR1: `derived_properties_follow_from_the_others` refuses a character with any one of the ten properties the wrong way
round: the letters of the first line and the signs of the second one between them have and have not each of them. -/
theorem wrong_core_properties_are_refused :
    ∀ c ∈ [0x41, 0x61, 0x1C5, 0x5D0, 0x300, 0x33, 0x2160,
        0x20, 0x2B, 0x2D, 0x5E, 0xAD, 0x600, 0x2E2F, 0x378],
      let p := reference.core c
      p.AreDerived ∧ [{ p with isMath := !p.isMath }, { p with isLowercase := !p.isLowercase }, { p with isUppercase := !p.isUppercase },
        { p with isCased := !p.isCased }, { p with isCaseIgnorable := !p.isCaseIgnorable }, { p with isAlphabetic := !p.isAlphabetic },
        { p with isIdStart := !p.isIdStart }, { p with isIdContinue := !p.isIdContinue },
        { p with isGraphemeExtend := !p.isGraphemeExtend }, { p with isGraphemeBase := !p.isGraphemeBase }].all
          (fun wrong => ¬wrong.AreDerived) = true := by
  decide +kernel

/-- spec 061 FR20: a tree with a string in the wrong place is not ordered, and the string is not found there. -/
theorem trees_out_of_order_are_refused :
    let right := Strings.node 5 1 (.node 3 2 .none .none .none) (.node 8 3 .none .none .none) (.node 5 4 .none .none .none)
    let wrong := Strings.node 5 1 (.node 8 2 .none .none .none) (.node 3 3 .none .none .none) .none
    right.isOrdered 0 codePoints = true ∧ right.toList.all (fun (s, n) => right.find s = n) = true ∧
      right.toList = [([3], 2), ([5], 1), ([5, 5], 4), ([8], 3)] ∧
      wrong.isOrdered 0 codePoints = false ∧ ([8], 2) ∈ wrong.toList ∧ wrong.find [8] = 0 := by
  decide +kernel

/-- spec 061 FR20: which statements about the arithmetic of Hangul are wrong: with one trailing consonant more, the first one of
the next syllable would be composed. -/
theorem wrong_hangul_is_refused :
    let wrong (a b : Nat) := match Hangul.index? a, Nat.ble b (Hangul.TBase + Hangul.TCount) with
      | some i, true => if i % Hangul.TCount = 0 then some (a + (b - Hangul.TBase)) else none
      | _, _ => none
    wrong 0xAC00 0x11C3 = some 0xAC1C ∧ Hangul.mapping? 0xAC1C ≠ some [0xAC00, 0x11C3] ∧ Hangul.compose? 0xAC00 0x11C3 = none := by
  decide +kernel

/-- spec 061 FR1: mappings to one code point, to several and to none, and the numbers and scripts of characters. -/
theorem values_of_every_kind :
    reference.uppercaseMapping 0xDF = [0x53, 0x53] ∧ reference.simpleUppercaseMapping 0xDF = [0xDF] ∧
    reference.titlecaseMapping 0x1C4 = [0x1C5] ∧ reference.lowercaseMapping 0x130 = [0x69, 0x307] ∧
    reference.caseFolding 0x1E9E = [0x73, 0x73] ∧ reference.simpleCaseFolding 0x1E9E = [0xDF] ∧
    reference.nfkcCasefold 0xAD = [] ∧ reference.nfkcCasefold 0x1F0 = [0x1F0] ∧
    reference.decompositionMapping 0xC5 = [0x41, 0x30A] ∧ reference.decompositionMapping 0xD4DB = [0xD4CC, 0x11B6] ∧
    reference.bidiPairedBracket 0x28 = some [0x29] ∧ reference.equivalentUnifiedIdeograph 0x2F00 = some [0x4E00] ∧
    reference.bidiMirroringGlyph 0x2209 = some [0x220C] ∧ reference.bestFits.contains 0x2209 = true ∧
    reference.canonicalCombiningClass 0x301 = 230 ∧ reference.block 0x1F600 = .Emoticons ∧
    (reference.numericValue 0xBD).map (fun n => (n.num, n.den)) = some (1, 2) ∧
    (reference.numericValue 0xF33).map (fun n => (n.num, n.den)) = some (-1, 2) ∧
    reference.scriptExtensions 0x41 = [.Latin] ∧ reference.scriptExtensions 0x1CF5 = [.Bengali] := by
  decide +kernel

/-- spec 061 FR1, FR5, FR10, FR11: what the files say that are not about the properties of single code points. -/
theorem entries_of_the_other_files :
    (reference.idnaStatus 0x41, reference.idnaMapping 0x41, reference.idnaMapping 0x61) = (.mapped, some [0x61], none) ∧
    (reference.idnaStatus 0x200C, reference.idnaMapping 0x200C) = (.deviation, some []) ∧
    (reference.idna2008 0x61, reference.idna2008 0x21, reference.idna2008 0x19DA) = (.allowed, .nv8, .xv8) ∧
    -- A contraction, and what is none though it begins like one; an element that is variable, and one that is not.
    reference.collationEntry? [0x6C, 0xB7] = some [⟨false, 0x25DB, 0x20, 2⟩, ⟨false, 0, 0x11F, 2⟩] ∧
    reference.collationEntry? [0x6C, 0x6C] = none ∧ reference.collationEntry? [] = none ∧
    (reference.collationEntry? [0x20]).map (·.map (·.isVariable)) = some [true] ∧
    (reference.collationEntry? [0xFDFA]).map (·.length) = some 18 ∧ reference.collationEntry? [0x4E00] = none ∧
    (reference.implicitBase? 0x17000, reference.implicitBase? 0x4E00) = (some 0xFB00, none) ∧
    [[0x1F468, 0x200D, 0x1F469, 0x200D, 0x1F467], [0x1F468, 0x200D, 0x1F469, 0x200D], [0x23, 0xFE0F, 0x20E3], [0x1F600]].map
      reference.emojiSequence? = [some .zwj, none, some .keycap, some .basicEmoji] ∧
    [reference.variation? 0x23 0xFE0E, reference.variation? 0x23 0xFE0F, reference.variation? 0x30 0xFE00, reference.variation? 0x41 0xFE00]
      = [some .textStyle, some .emojiStyle, some (.glyph none), none] ∧
    reference.specialCases.length = 16 ∧ reference.turkicFoldings = [(0x49, [0x131]), (0x130, [0x69])] := by
  decide +kernel

/-- spec 061 FR1, FR12: the names of properties and values, exactly and by loose matching (UAX44-LM3), whose examples these
are. [UAX #44: 5.9.3/prose-2/1, 2, prose-3, prose-4, prose-5] -/
theorem names_are_matched_loosely :
    ["linebreak", "Line-break", "LB", "is line break"].all
      (fun name => (propertyByLooseName? name).map (·.names) = some ["lb", "Line_Break"]) = true ∧
    (property? "Line_Break").map (·.names) = some ["lb", "Line_Break"] ∧ (property? "linebreak").isNone = true ∧
    (propertyByLooseName? "Hyphen").isNone = true ∧
    -- Greek by a name that a program reads, and the value of alpha.
    (property? "sc").bind (·.place? "Grek") = some Script.Greek.ctorIdx ∧
    (property? "Script").map (·.value reference 0x3B1) = some (.named Script.Greek.ctorIdx) ∧
    (property? "Upper").map (·.value reference 0x3B1) = some (.binary false) ∧
    Named.ofLooseName? LineBreak "ba" = some .BA ∧ Named.ofLooseName? LineBreak "IS" = some .IS ∧
    ["Greek", "isGreek", "Is_Greek", "grek"].all (fun name => Named.ofLooseName? Script name = some .Greek) = true ∧
    Named.ofName? Script "isGreek" = none ∧ Named.ofName? Script "Qaai" = some .Inherited ∧
    Named.names (α := Script) .Inherited = ["Zinh", "Inherited", "Qaai"] ∧
    -- Isolated of Decomposition_Type is the only value whose name begins with `is`.
    Named.ofLooseName? DecompositionType "iso" = some .Isolated ∧
    (edition? v17_0_0.version).map (·.version) = some v17_0_0.version ∧ (edition? "1.0").isNone = true := by
  decide +kernel

end Unicode.DatabaseTest
