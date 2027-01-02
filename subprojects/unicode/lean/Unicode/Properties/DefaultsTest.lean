import Unicode.Database
import Unicode.Properties.PointSets

/-!
# Values of code points that no file lists, by UAX #44 §2.2 and §4.2

They are said of all code points that are not assigned, which a table of the annex names with its exceptions, and not only of a few.
-/

namespace Unicode.DefaultsTest

open Database PointSets

/-! ## Values of code points that no line has (§2.2, §4.2.9) -/

/-- spec 061 FR1: UAX #44 §4.2.9/table-1, §4.2.9/prose-1, §4.2.9/prose-2, §4.2.9/prose-4, §4.2.9/requirement-1 and §2.2/prose-1, of all code points that are not assigned: each binary property but two is no, Extended_Pictographic and Default_Ignorable_Code_Point being the two, and noncharacters are such; each mapping of text leads to the
code point itself, and each of a few characters to nothing; the age, the script, the number and its type, the decomposition, the block outside of all blocks and the combining class are as the table has them. [UAX #44: 2.2/prose-1/1, 2; 4.2.9/prose-2/1, 4; 5.7.3/prose-1/3, 4; explains: 4.2.9/prose-2/3; Unicode Standard: 3.5.3/requirement-2/1, 2, prose-3; 3.11.2/prose-3/2] -/
theorem values_of_unassigned_code_points :
    Nat.land free (withClass reference fun k => Class.canonicalCombiningClass k != 0 || Class.numericType k != .None || Class.script k != .Unknown || Class.age k != .Unassigned || Class.decompositionType k != .None) = Nat.land free (havingOne Gen.isNoncharacterCodePointOfClass) ∧
    Nat.land (havingOne Gen.isNoncharacterCodePointOfClass) (withClass reference fun k => Class.canonicalCombiningClass k != 0 || Class.numericType k != .None || Class.script k != .Unknown || Class.decompositionType k != .None) = 0 ∧
    ([reference.caseFoldingTable, reference.lowercaseMappingTable, reference.uppercaseMappingTable, reference.titlecaseMappingTable, reference.decompositionMappingTable, reference.bidiMirroringGlyphTable, reference.bidiPairedBracketTable, reference.equivalentUnifiedIdeographTable].all
      fun t => Nat.land free t.used == 0) = true ∧
    ((reference.lowercaseMapping 0x378, reference.bidiPairedBracket 0x378, reference.numericValue 0x378, reference.block 0x2FFFF), (reference.bidiPairedBracket 0x41, reference.bidiMirroringGlyph 0x41)) = (([0x378], none, none, .No_Block), none, none) := by
  decide +kernel

/-- spec 061 FR1, FR2: UAX #44 §5.7.5/table-1, its last row, and §4.2.9/table-1: what is not assigned has Yes for all four forms, and so has every code point without a mapping and without a composition. [UAX #44: 5.7.5/prose-2/1, 3, 4] -/
theorem quick_checks_of_unassigned_code_points :
    Nat.land free (withClass reference fun k => Class.nfcQuickCheck k != .Yes || Class.nfdQuickCheck k != .Yes || Class.nfkcQuickCheck k != .Yes || Class.nfkdQuickCheck k != .Yes) = 0 ∧
    [0x378, 0x41, 0x301, 0x340, 0xE9].map (fun c => (reference.nfcQuickCheck c, reference.nfdQuickCheck c)) = [(.Yes, .Yes), (.Yes, .Yes), (.Maybe, .Yes), (.No, .No), (.Yes, .No)] := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §4.2.9/prose-4 and §2.2/prose-1, the last sentence: a binary property that isn't Extended_Pictographic is no for every unassigned code point, but for those that are noncharacters, which have that property, and for some that are ignored by default, whose property is derived from a list that has them. [UAX #44: 2.2/prose-1/3] -/
theorem binary_values_of_unassigned_code_points :
    (properties.filter fun p => p.values.length == 2 && p.place? "Y" == some 1).filterMap (fun p => match p.value reference 0x378 with | .binary false => none | _ => some p.names) = [] ∧
    Nat.land free (havingOne Gen.isNoncharacterCodePointOfClass) = havingOne Gen.isNoncharacterCodePointOfClass ∧
    (reference.isDefaultIgnorableCodePoint 0xE0FFF, reference.isOtherDefaultIgnorableCodePoint 0xE0FFF, reference.generalCategory 0xE0FFF) = (true, true, .Cn) := by
  decide +kernel

/-- spec 061 FR1, FR3: UAX #44 §4.2.9/table-1, its row of Bidi_Class: of the code points that are not assigned, the noncharacters and those that are ignored by default are neutral to boundaries; those of the blocks for scripts from right to left are R or AL, those among the currency signs ET, and all others L. [UAX #9: 3.2/requirement-1/1, 4; Unicode Standard: 3.5.3/prose-1/1 to 3] -/
theorem defaults_of_bidi_class :
    (let has (value : BidiClass) := Nat.land free (having Gen.bidiClassOfClass fun n => BidiClass.ofNat n == value)
     let neutral := Nat.land free (Nat.lor (havingOne Gen.isNoncharacterCodePointOfClass) (havingOne Gen.isDefaultIgnorableCodePointOfClass))
     has .BN = neutral ∧
      has .AL = less (Nat.land free (ranges [(0x600, 0x7BF), (0x860, 0x8FF), (0xFB50, 0xFDCF), (0xFDF0, 0xFDFF), (0xFE70, 0xFEFF), (0x10D00, 0x10D3F), (0x10EC0, 0x10EFF), (0x10F30, 0x10F6F), (0x1EC70, 0x1ECBF), (0x1ED00, 0x1ED4F), (0x1EE00, 0x1EEFF)])) neutral ∧
      has .R = less (Nat.land free (ranges [(0x590, 0x5FF), (0x7C0, 0x85F), (0xFB1D, 0xFB4F), (0x10800, 0x10CFF), (0x10D40, 0x10EBF), (0x10F00, 0x10F2F), (0x10F70, 0x10FFF), (0x1E800, 0x1EC6F), (0x1ECC0, 0x1ECFF), (0x1ED50, 0x1EDFF), (0x1EF00, 0x1EFFF)])) neutral ∧
      has .ET = Nat.land free (range 0x20A0 0x20CF) ∧ Nat.lor (has .L) (Nat.lor (has .BN) (Nat.lor (has .AL) (Nat.lor (has .R) (has .ET)))) = free) := by
  decide +kernel

/-- spec 061 FR1, FR4: UAX #44 §4.2.9.1/prose-3, where it is so and where not: of the code points that are not assigned, those that belong to ideographs have ID, and those of two ranges for pictures, without the block of U+1F800 (`uax44-slips`); those of the currency signs have PR, and all others XX. [UTS #51: 1.4.1/prose-5/2; UAX #44: 2.1.2/requirement-5/1; 4.2.9.1/prose-3/1, 2; explains: 2.1.2/requirement-5/2; 4.2.9.1/prose-3/3] -/
theorem defaults_of_line_break :
    (let has (value : LineBreak) := Nat.land free (having Gen.lineBreakOfClass fun n => LineBreak.ofNat n == value)
     has .ID = Nat.land free (ranges [(0x3400, 0x4DBF), (0x4E00, 0x9FFF), (0xF900, 0xFAFF), (0x1F000, 0x1F7FF), (0x1F900, 0x1FAFF), (0x1FC00, 0x1FFFD), (0x20000, 0x2FFFD), (0x30000, 0x3FFFD)]) ∧
      has .PR = Nat.land free (range 0x20A0 0x20CF) ∧ Nat.lor (has .ID) (Nat.lor (has .PR) (has .XX)) = free ∧
      Nat.land (has .XX) (range 0x1F000 0x1FAFF) = ranges [(0x1F80C, 0x1F80F), (0x1F848, 0x1F84F), (0x1F85A, 0x1F85F), (0x1F888, 0x1F88F), (0x1F8AE, 0x1F8AF), (0x1F8BC, 0x1F8BF), (0x1F8C2, 0x1F8CF), (0x1F8D9, 0x1F8FF)]) := by
  decide +kernel

/-- spec 061 FR1, FR4, FR10: UAX #44 §4.2.9.1/prose-4: of the code points that are not assigned, those from U+1F000 to U+1FAFF and from U+1FC00 to U+1FFFD are pictographic, and no others. [UTS #51: 1.4.1/prose-5/2; explains: 1.4.1/prose-5/1, 3; UAX #44: 4.2.9.1/prose-4/1; explains: 4.2.9.1/prose-4/2, 3] -/
theorem defaults_of_extended_pictographic :
    Nat.land free (havingOne Gen.isExtendedPictographicOfClass) = Nat.land free (ranges [(0x1F000, 0x1FAFF), (0x1FC00, 0x1FFFD)]) ∧
    [0x1F02C, 0x1FFFD, 0x1FFFE, 0x378].map (fun c => (reference.generalCategory c, reference.isExtendedPictographic c)) = [(.Cn, true), (.Cn, true), (.Cn, false), (.Cn, false)] := by
  decide +kernel

/-- spec 061 FR1, FR9: UAX #44 §4.2.9.1/prose-2: of the code points that are not assigned, those of the blocks for ideographs are wide, and all others neutral. [UAX #44: 4.2.9.1/prose-2/1; explains: 4.2.9.1/prose-2/2] -/
theorem defaults_of_east_asian_width :
    (let has (value : EastAsianWidth) := Nat.land free (having Gen.eastAsianWidthOfClass fun n => EastAsianWidth.ofNat n == value)
     has .W = Nat.land free (ranges [(0x3400, 0x4DBF), (0x4E00, 0x9FFF), (0xF900, 0xFAFF), (0x20000, 0x2FFFD), (0x30000, 0x3FFFD)]) ∧ Nat.lor (has .W) (has .N) = free) := by
  decide +kernel

/-- spec 061 FR1, FR9: UAX #44 §4.2.9.1/prose-5: of the code points that are not assigned, all are upright or rotated; those of a script that is written upright, of two blocks for pictures, and of one for a notation, are upright, and those of Latin, Hebrew and Arabic blocks are not. [UAX #44: 4.2.9.1/prose-5/1; explains: 4.2.9.1/prose-5/2] -/
theorem defaults_of_vertical_orientation :
    (let has (value : VerticalOrientation) := Nat.land free (having Gen.verticalOrientationOfClass fun n => VerticalOrientation.ofNat n == value); Nat.lor (has .Upright) (has .Rotated) = free) ∧
    [0x3040, 0xA48D, 0xD7FF, 0x1F6ED, 0x1FADE, 0x1D2F4, 0x378, 0x5FF, 0x74B].map (fun c => (reference.generalCategory c, reference.verticalOrientation c)) = .replicate 6 (.Cn, .Upright) ++ .replicate 3 (.Cn, .Rotated) := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §4.2.11/requirement-1, §4.2.11/data-2 and §4.2.11/prose-3: a mapping to another character, one to none, one to two, and one that no line has, which leads to the character itself. [UAX #44: 4.2.9/prose-2/2; 4.2.11/requirement-1/3 to 5, prose-3/1, 2] -/
theorem mappings_to_nothing : [0xAA, 0xAD, 0xAF, 0xAE].map reference.nfkcCasefold = [[0x61], [], [0x20, 0x304], [0xAE]] := by decide +kernel

/-- spec 061 FR1: UAX #44 §4.2.11/prose-2: what U+0022 has where its line has empty fields. [UAX #44: 4.2.11/prose-2/1, 2, requirement-1/1, 2] -/
theorem values_of_a_quotation_mark :
    (reference.numericValue 0x22, reference.numericType 0x22, reference.simpleUppercaseMapping 0x22, reference.simpleLowercaseMapping 0x22, reference.decompositionMapping 0x22) = (none, .None, [0x22], [0x22], [0x22]) ∧
    (reference.generalCategory 0x22, reference.canonicalCombiningClass 0x22, reference.bidiClass 0x22, reference.isBidiMirrored 0x22) = (.Po, 0, .ON, false) := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §4.2.3/prose-2, §4.2.3/data-1 and §4.2.3/data-2: each code point of a range has the value: all ideographs of the first block, which end at U+9FFF (`uax44-slips`), and the ends of two blocks. [UAX #44: 4.2.3/prose-2/1, 2] -/
theorem values_of_ranges :
    Nat.land (range 0x4E00 0x9FFF) (havingCategory [.Lo]) = range 0x4E00 0x9FFF ∧ Nat.land (range 0x4E00 0x9FFF) (having Gen.bidiClassOfClass fun n => BidiClass.ofNat n == .L) = range 0x4E00 0x9FFF ∧
    ([0, 0x41, 0x7F, 0x80, 0xFF, 0x100].map reference.block) = [.Basic_Latin, .Basic_Latin, .Basic_Latin, .Latin_1_Supplement, .Latin_1_Supplement, .Latin_Extended_A] := by
  decide +kernel

end Unicode.DefaultsTest
