import Unicode.Gen.Roots
import Unicode.Properties.PointSets
import Unicode.Segmentation.Lines

/-!
# The classes of UAX #14 by its text, and what its rules give

§5.1 describes each class, by other properties or with the characters of a table. The values are those of the data file; here what the annex says of them is held to them for every code point.
-/

namespace Unicode.Segmentation.LinesTest

open Database PointSets

/-- The code points with one of some classes, as the file has them, before LB1. -/
private def classed (values : List LineBreak) : Nat := having Gen.lineBreakOfClass fun n => values.contains (LineBreak.ofNat n)

private def withScript (value : Script) : Nat := having Gen.scriptOfClass fun n => Script.ofNat n == value


private def withIndic (values : List IndicSyllabicCategory) : Nat := having Gen.indicSyllabicCategoryOfClass fun n => values.contains (IndicSyllabicCategory.ofNat n)

private def union (sets : List Nat) : Nat := sets.foldl Nat.lor 0

/-- The tables of §5.1 whose rows are code points of one class: the class that the heading has, and the rows. -/
private def tables : List (LineBreak × List (Nat × Nat)) := [
  (.AI, [(0x24EA, 0x24EA), (0x2780, 0x2793)]),
  (.AK, [(0x1B05, 0x1B33), (0x1B45, 0x1B4C), (0xA984, 0xA9B2), (0x11005, 0x11037), (0x11071, 0x11072), (0x11075, 0x11075), (0x11305, 0x1130C), (0x1130F, 0x11310), (0x11313, 0x11328), (0x1132A, 0x11330), (0x11332, 0x11333), (0x11335, 0x11339), (0x11360, 0x11361), (0x11F04, 0x11F10), (0x11F12, 0x11F33)]),
  (.AP, [(0x11003, 0x11004), (0x11F02, 0x11F02)]),
  (.AS, [(0x1B50, 0x1B59), (0x1BC0, 0x1BE5), (0xA9D0, 0xA9D9), (0xAA00, 0xAA28), (0xAA50, 0xAA59), (0x11066, 0x1106F), (0x11350, 0x11350), (0x1135E, 0x1135F), (0x11950, 0x11959), (0x11EE0, 0x11EF1), (0x11F50, 0x11F59)]),
  (.BA, [(0x1680, 0x1680), (0x2000, 0x2006), (0x2008, 0x200A), (0x205F, 0x205F), (0x3000, 0x3000)]),
  (.BA, [(0x9, 0x9)]),
  (.BA, [(0xF0B, 0xF0B), (0x1361, 0x1361), (0x17D8, 0x17D8), (0x17DA, 0x17DA)]),
  (.BA, [(0x2027, 0x2027)]),
  (.BA, [(0x7C, 0x7C)]),
  (.BA, [(0x2012, 0x2013)]),
  (.BA, [(0x16EB, 0x16ED), (0x2056, 0x2056), (0x2058, 0x205B), (0x205D, 0x205E), (0x2E19, 0x2E19), (0x2E2A, 0x2E2D), (0x2E30, 0x2E30), (0x10100, 0x10102), (0x1039F, 0x1039F), (0x103D0, 0x103D0), (0x1091F, 0x1091F), (0x12470, 0x12470)]),
  (.BA, [(0x964, 0x965), (0xE5A, 0xE5B), (0x104A, 0x104B), (0x1735, 0x1736), (0x17D4, 0x17D5), (0x1B5E, 0x1B5F), (0xA8CE, 0xA8CF), (0xAA5D, 0xAA5F), (0x10A56, 0x10A57)]),
  (.BA, [(0xF34, 0xF34), (0xF7F, 0xF7F), (0xF85, 0xF85), (0xFBE, 0xFBF), (0xFD2, 0xFD2)]),
  (.BA, [(0x1804, 0x1805), (0x1B5A, 0x1B5B), (0x1B5D, 0x1B5D), (0x1B60, 0x1B60), (0x1C3B, 0x1C3F), (0x1C7E, 0x1C7F), (0x2CFA, 0x2CFC), (0x2CFF, 0x2CFF), (0x2E0E, 0x2E15), (0xA60D, 0xA60D), (0xA60F, 0xA60F), (0xA92E, 0xA92F), (0x10A50, 0x10A55), (0x11EF7, 0x11EF8)]),
  (.BA, [(0xA9CF, 0xA9CF), (0xAA40, 0xAA42), (0xAA44, 0xAA4B), (0x1133D, 0x1133D), (0x1135D, 0x1135D), (0x11EF2, 0x11EF2)]),
  (.BB, [(0xB4, 0xB4), (0x1FFD, 0x1FFD)]),
  (.BB, [(0x2DF, 0x2DF)]),
  (.BB, [(0x2C8, 0x2C8), (0x2CC, 0x2CC)]),
  (.BB, [(0xF01, 0xF04), (0xF06, 0xF07), (0xF09, 0xF0A), (0xFD0, 0xFD1), (0xFD3, 0xFD3), (0xA874, 0xA875)]),
  (.BB, [(0x1806, 0x1806)]),
  (.B2, [(0x2014, 0x2014)]),
  (.BK, [(0xB, 0xC)]),
  (.BK, [(0x2028, 0x2028)]),
  (.BK, [(0x2029, 0x2029)]),
  (.CB, [(0xFFFC, 0xFFFC)]),
  (.CJ, [(0x3041, 0x3041), (0x3043, 0x3043), (0x3045, 0x3045), (0x30A1, 0x30A1), (0x30A3, 0x30A3), (0x30A5, 0x30A5), (0x30FC, 0x30FC), (0xFF67, 0xFF70)]),
  (.CL, [(0x3001, 0x3002), (0xFE10, 0xFE12), (0xFE50, 0xFE50), (0xFE52, 0xFE52), (0xFF0C, 0xFF0C), (0xFF0E, 0xFF0E), (0xFF61, 0xFF61), (0xFF64, 0xFF64)]),
  (.CP, [(0x29, 0x29), (0x5D, 0x5D), (0x2E56, 0x2E56), (0x2E58, 0x2E58), (0x2E5A, 0x2E5A), (0x2E5C, 0x2E5C)]),
  (.CR, [(0xD, 0xD)]),
  (.EB, [(0x1F466, 0x1F466), (0x1F478, 0x1F478), (0x1F6B4, 0x1F6B4)]),
  (.EM, [(0x1F3FB, 0x1F3FF)]),
  (.EX, [(0x21, 0x21), (0x3F, 0x3F), (0x5C6, 0x5C6), (0x61B, 0x61B), (0x61E, 0x61F), (0x6D4, 0x6D4), (0x7F9, 0x7F9), (0xF0D, 0xF0D), (0xFF01, 0xFF01), (0xFF1F, 0xFF1F)]),
  (.GL, [(0xA0, 0xA0), (0x180E, 0x180E), (0x202F, 0x202F)]),
  (.GL, [(0x1107F, 0x1107F), (0x13430, 0x13436), (0x13439, 0x1343B), (0x16FE4, 0x16FE4)]),
  (.GL, [(0x2007, 0x2007)]),
  (.GL, [(0x2011, 0x2011)]),
  (.GL, [(0xF08, 0xF08), (0xF0C, 0xF0C), (0xF12, 0xF12)]),
  (.GL, [(0x35C, 0x362)]),
  (.GL, [(0xFE20, 0xFE20), (0xFE22, 0xFE22), (0xFE24, 0xFE24), (0xFE26, 0xFE27), (0xFE29, 0xFE29), (0xFE2B, 0xFE2B), (0xFE2D, 0xFE2E)]),
  (.HH, [(0x58A, 0x58A), (0x5BE, 0x5BE), (0x1400, 0x1400), (0x2010, 0x2010), (0x2E17, 0x2E17), (0x2E40, 0x2E40), (0x2E5D, 0x2E5D), (0x10D6E, 0x10D6E), (0x10EAD, 0x10EAD)]),
  (.HH, [(0xAD, 0xAD)]),
  (.HY, [(0x2D, 0x2D)]),
  (.IN, [(0x2024, 0x2026), (0xFE19, 0xFE19)]),
  (.IS, [(0x2C, 0x2C), (0x2E, 0x2E), (0x3A, 0x3B), (0x37E, 0x37E), (0x589, 0x589), (0x60C, 0x60D), (0x7F8, 0x7F8), (0x2044, 0x2044)]),
  (.LF, [(0xA, 0xA)]),
  (.NL, [(0x85, 0x85)]),
  (.NS, [(0x17D6, 0x17D6), (0x203C, 0x203D), (0x2047, 0x2049), (0x3005, 0x3005), (0x301C, 0x301C), (0x303B, 0x303C), (0x309B, 0x309E), (0x30A0, 0x30A0), (0x30FB, 0x30FB), (0x30FD, 0x30FE), (0xFE13, 0xFE13), (0xFE54, 0xFE55), (0xFF1A, 0xFF1B), (0xFF65, 0xFF65), (0xFF9E, 0xFF9F)]),
  (.NU, [(0x66B, 0x66C)]),
  (.OP, [(0xA1, 0xA1), (0xBF, 0xBF), (0x2E18, 0x2E18)]),
  (.PO, [(0x25, 0x25), (0xA2, 0xA2), (0xB0, 0xB0), (0x60B, 0x60B), (0x66A, 0x66A), (0x2030, 0x2037), (0x20A7, 0x20A7), (0x2103, 0x2103), (0x2109, 0x2109), (0xFDFC, 0xFDFC), (0xFE6A, 0xFE6A), (0xFF05, 0xFF05), (0xFFE0, 0xFFE0)]),
  (.PR, [(0x2B, 0x2B), (0x5C, 0x5C), (0xB1, 0xB1), (0x2116, 0x2116), (0x2212, 0x2213)]),
  (.QU, [(0x22, 0x22), (0x27, 0x27), (0x275B, 0x275E), (0x2E00, 0x2E01), (0x2E06, 0x2E08), (0x2E0B, 0x2E0B)]),
  (.RI, [(0x1F1E6, 0x1F1FF)]),
  (.SP, [(0x20, 0x20)]),
  (.SY, [(0x2F, 0x2F)]),
  (.VF, [(0x1BF2, 0x1BF3)]),
  (.VI, [(0x1B44, 0x1B44), (0xA9C0, 0xA9C0), (0x11046, 0x11046), (0x1134D, 0x1134D), (0x11F42, 0x11F42)]),
  (.WJ, [(0x2060, 0x2060), (0xFEFF, 0xFEFF)]),
  (.ZW, [(0x200B, 0x200B)]),
  (.ZWJ, [(0x200D, 0x200D)])
]

/-- Whether each of `count` code points from one on has a class. -/
private def haveClass (value : LineBreak) : (count first : Nat) → Bool
  | 0, _ => true
  | count + 1, first => reference.lineBreak first == value && haveClass value count (first + 1)

/-- spec 061 FR1, FR4: every code point in 60 tables of §5.1 has the class under whose heading the table stands. [UAX #14: heading-16/table-1; heading-17/table-1; heading-19/table-1; heading-20/table-1; heading-22/table-1; heading-23/table-1; heading-24/table-1; heading-24/table-2; heading-24/table-3; heading-24/table-4; heading-25/table-1; heading-26/table-1; heading-27/table-1; heading-28/table-1; heading-29/table-1; heading-31/table-1; heading-31/table-2; heading-31/table-3; heading-32/table-1; heading-33/table-1; heading-34/table-1; heading-35/table-1; heading-35/table-2; heading-35/table-3; heading-37/table-1; heading-39/table-1; heading-43/table-1; heading-44/table-1; heading-45/table-1; heading-46/table-1; heading-47/table-1; heading-48/table-1; heading-48/table-2; heading-48/table-3; heading-48/table-4; heading-48/table-5; heading-48/table-6; heading-48/table-7; heading-51/table-1; heading-52/table-1; heading-53/table-1; heading-59/table-1; heading-60/table-1; heading-64/table-1; heading-65/table-1; heading-66/table-1; heading-67/table-1; heading-68/table-1; heading-69/table-1; heading-70/table-1; heading-71/table-1; heading-72/table-1; heading-75/table-1; heading-76/table-1; heading-77/table-1; heading-78/table-1; heading-79/table-1; heading-81/table-1; heading-82/table-1; heading-60/prose-4] -/
theorem classes_by_the_tables_of_5_1 : tables.all (fun (value, rows) => rows.all fun (first, last) => haveClass value (last + 1 - first) first) = true := by
  decide +kernel

/-- spec 061 FR1, FR4: of every class of code points that the database has, by the table of each property: what an emoji modifier can change, the modifiers, regional indicators, syllables and jamo by their type, Hebrew letters,
surrogates, and what nobody has assigned and has no class of its own, with private characters. This is what `classes_that_are_properties` rests on. -/
private theorem sets_that_are_properties :
    let of (value : LineBreak) := Gen.lineBreakOfClass.bits fun n => LineBreak.ofNat n == value
    let syllable (value : HangulSyllableType) := Gen.hangulSyllableTypeOfClass.bits fun n => HangulSyllableType.ofNat n == value
    let category (values : List GeneralCategory) := Gen.generalCategoryOfClass.bits fun n => values.contains (GeneralCategory.ofNat n)
    of .EB = Gen.isEmojiModifierBaseOfClass.bits (Nat.beq · 1) ∧ of .EM = Gen.isEmojiModifierOfClass.bits (Nat.beq · 1) ∧ of .RI = Gen.isRegionalIndicatorOfClass.bits (Nat.beq · 1) ∧
    of .H2 = syllable .LV_Syllable ∧ of .H3 = syllable .LVT_Syllable ∧ of .JL = syllable .Leading_Jamo ∧ of .JV = syllable .Vowel_Jamo ∧ of .JT = syllable .Trailing_Jamo ∧
    of .HL = Nat.land (category [.Lu, .Ll, .Lt, .Lm, .Lo]) (Gen.scriptOfClass.bits fun n => Script.ofNat n == .Hebrew) ∧ of .SG = category [.Cs] ∧
    of .XX = less (category [.Cn, .Co]) (Nat.lor (of .ID) (of .PR)) := by
  decide +kernel

private theorem tables_have_their_shape : ∀ t ∈ [Gen.lineBreakOfClass, Gen.isEmojiModifierBaseOfClass, Gen.isEmojiModifierOfClass, Gen.isRegionalIndicatorOfClass, Gen.hangulSyllableTypeOfClass, Gen.generalCategoryOfClass, Gen.scriptOfClass],
    t.isShaped = true ∧ t.half = 4096 := by
  decide +kernel

/-- spec 061 FR1, FR4: classes that are another property, of every code point of both versions: what an emoji modifier can change, the modifiers, regional indicators, syllables and jamo by their type, Hebrew letters, surrogates, and
private characters with what nobody has assigned and has no class of its own. [UAX #14: heading-45/prose-2/1, 2; heading-46/prose-2/1, 2; heading-49/prose-2; heading-50/prose-2/1; heading-57/prose-4; heading-61/prose-2; heading-62/prose-2;
heading-63/prose-2; heading-72/prose-2/1; heading-74/requirement-1/1; heading-80/prose-2/1, 2; explains: heading-50/prose-2/2; heading-72/prose-2/2] -/
theorem classes_that_are_properties (db : Database) (c : Nat) :
    (db.lineBreak c == .EB) = db.isEmojiModifierBase c ∧ (db.lineBreak c == .EM) = db.isEmojiModifier c ∧ (db.lineBreak c == .RI) = db.isRegionalIndicator c ∧
    (db.lineBreak c == .H2) = (db.hangulSyllableType c == .LV_Syllable) ∧ (db.lineBreak c == .H3) = (db.hangulSyllableType c == .LVT_Syllable) ∧
    (db.lineBreak c == .JL) = (db.hangulSyllableType c == .Leading_Jamo) ∧ (db.lineBreak c == .JV) = (db.hangulSyllableType c == .Vowel_Jamo) ∧ (db.lineBreak c == .JT) = (db.hangulSyllableType c == .Trailing_Jamo) ∧
    (db.lineBreak c == .HL) = ([.Lu, .Ll, .Lt, .Lm, .Lo].contains (db.generalCategory c) && db.script c == .Hebrew) ∧ (db.lineBreak c == .SG) = [.Cs].contains (db.generalCategory c) ∧
    (db.lineBreak c == .XX) = ([.Cn, .Co].contains (db.generalCategory c) && !(db.lineBreak c == .ID || db.lineBreak c == .PR)) := by
  have hk : db.classOf c < 8192 := Nat.mod_lt _ (by decide)
  have bit {t : Table} (h : t.isShaped = true ∧ t.half = 4096) (p : Nat → Bool) : (t.bits p).testBit (db.classOf c) = p (t.get (db.classOf c)) := by
    have hk : db.classOf c < 2 * t.half := by rw [h.2]; exact hk
    rw [Table.testBit_bits h.1]
    simp only [hk, decide_true, Bool.true_and]
  have same {a b : Nat} (h : a = b) : a.testBit (db.classOf c) = b.testBit (db.classOf c) := by rw [h]
  have without (a b i : Nat) : (less a b).testBit i = (a.testBit i && !b.testBit i) := by
    rw [less, show Nat.xor a (Nat.land a b) = a ^^^ (a &&& b) from rfl, Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hs := tables_have_their_shape
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := sets_that_are_properties
  replace h1 := same h1; replace h2 := same h2; replace h3 := same h3; replace h4 := same h4; replace h5 := same h5; replace h6 := same h6; replace h7 := same h7; replace h8 := same h8; replace h9 := same h9
  replace h10 := same h10; replace h11 := same h11
  rw [show Nat.land = (· &&& ·) from rfl] at h9
  rw [without, show Nat.lor = (· ||| ·) from rfl] at h11
  simp only [Nat.testBit_and, Nat.testBit_or, bit s1, bit s2, bit s3, bit s4, bit s5, bit s6, bit s7] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- spec 061 FR1, FR4: of the currency symbols that nobody has assigned yet, 11, all have PR. [UAX #14: heading-70/prose-3/2] -/
theorem free_currencies : haveClass .PR 11 0x20C5 = true ∧ (List.range' 0x20C5 11).all (fun c => reference.generalCategory c == .Cn) = true ∧ reference.lineBreak 0x20D0 = .CM := by
  decide +kernel

/-- spec 061 FR1, FR4: classes that have all of a category: marks that open and close, those of quotations, and currencies, each with further characters. [UAX #14: heading-39/prose-3/1, 2; heading-68/requirement-1/3; heading-70/prose-3/1;
heading-71/prose-4] -/
theorem classes_that_have_a_category :
    less (havingCategory [.Ps]) (classed [.OP]) = 0 ∧ less (havingCategory [.Pe]) (classed [.CL, .CP]) = 0 ∧ less (havingCategory [.Pi, .Pf]) (classed [.QU]) = 0 ∧ less (havingCategory [.Sc]) (classed [.PR, .PO]) = 0 ∧
    less (classed [.CP]) (havingCategory [.Pe]) = 0 := by
  decide +kernel

/-! ## What the rules give for classes of their own (§2, §5.1) -/

/-- What a text has at each place, without its start and its end: `no`, `allowed` or `mandatory`. -/
private def within (text : List Nat) (tailoring : Tailoring := {}) (others : List (Option LineBreak) := []) : List Break := ((lineBreaks reference text tailoring others).tail.dropLast).filterMap (·.map (·.says))

/-- spec 061 FR4: table 1 of §2, a text for each row, with U+4E00, which can be divided from everything unless a rule says otherwise, or a letter where the row is about one; the class XX is a letter, and what a row leaves to others has
its tests by itself. [UAX #14: 2/table-1; heading-30/prose-2; heading-54/prose-2/1] -/
theorem behavior_by_table_1 :
    -- BK, CR, CR LF, LF, CM, NL: a line ends behind, and none in front of a mark.
    ([0x2028, 0xD, 0xA, 0x85].map fun c => within [0x4E00, c, 0x4E00]) = .replicate 4 [.no, .mandatory] ∧ within [0xD, 0xA, 0x4E00] = [.no, .mandatory] ∧ within [0x4E00, 0x308, 0x4E00] = [.no, .allowed] ∧
    -- WJ, ZW, GL, SP, ZWJ.
    within [0x4E00, 0x2060, 0x4E00] = [.no, .no] ∧ within [0x61, 0x200B, 0x61] = [.no, .allowed] ∧ within [0x4E00, 0xA0, 0x4E00] = [.no, .no] ∧ within [0x61, 0x20, 0x61] = [.no, .allowed] ∧ within [0x4E00, 0x200D, 0x4E00] = [.no, .no] ∧
    -- B2, BA, BB, HY with and without a digit, HH behind a letter and at the start of a word, CB.
    within [0x61, 0x2014, 0x61] = [.allowed, .allowed] ∧ within [0x4E00, 0x7C, 0x4E00] = [.no, .allowed] ∧ within [0x4E00, 0xB4, 0x4E00] = [.allowed, .no] ∧ within [0x4E00, 0x2D, 0x4E00] = [.no, .allowed] ∧ within [0x4E00, 0x2D, 0x31] = [.no, .no] ∧
    within [0x61, 0x2010, 0x61] = [.no, .allowed] ∧ within [0x20, 0x2010, 0x61] = [.allowed, .no] ∧ within [0x61, 0xFFFC, 0x61] = [.allowed, .allowed] ∧
    -- CL, CP, EX: not even behind a space. IN, NS: only behind one. OP: nothing behind it. QU: as it opens, closes or is both.
    ([0x7D, 0x29, 0x21].map fun c => (within [0x4E00, c, 0x4E00], within [0x4E00, 0x20, c])) = .replicate 3 ([.no, .allowed], [.no, .no]) ∧ pair reference 0x2026 0x2026 = .indirect ∧ pair reference 0x4E00 0x203C = .indirect ∧
    within [0x4E00, 0x28, 0x20, 0x4E00] = [.allowed, .no, .no] ∧ within [0x4E00, 0x201C, 0x4E00, 0x201D, 0x4E00] = [.allowed, .no, .no, .allowed] ∧ within [0x4E00, 0x22, 0x4E00] = [.no, .no] ∧
    -- IS, NU, PO, PR, SY.
    within [0x4E00, 0x2E, 0x31] = [.no, .no] ∧ within [0x31, 0x32, 0xA2] = [.no, .no] ∧ within [0x24, 0x31] = [.no] ∧ within [0x4E00, 0x2F, 0x4E00] = [.no, .allowed] ∧
    -- AL, EB, EM, HL, ID, jamo, RI, AP with AK and VI, AS with VF, XX.
    within [0x61, 0x62] = [.no] ∧ within [0x1F466, 0x1F3FB, 0x1F466] = [.no, .allowed] ∧ within [0x2F, 0x5D0, 0x61] = [.no, .no] ∧ within [0x4E00, 0x4E00, 0x25] = [.allowed, .no] ∧ within [0x1100, 0x1161, 0x11A8, 0x1100] = [.no, .no, .allowed] ∧
    within [0xAC00, 0xAC01] = [.allowed] ∧ within [0x61, 0x1F1E6, 0x1F1E7, 0x1F1E8, 0x1F1E9, 0x61] = [.allowed, .no, .allowed, .no, .allowed] ∧ within [0x11F02, 0x11F12, 0x11F42, 0x11F12] = [.no, .no, .no] ∧
    within [0x1BC0, 0x1BC0, 0x1BF2] = [.no, .no] ∧ within [0x61, 0xE000, 0x61] = [.no, .no] := by
  decide +kernel

/-- spec 061 FR4: ambiguous characters and small Kana, the rows AI and CJ of table 1: as letters or as ideographs by the width that their surroundings give them, and as what can begin a line or can't. [UAX #14: heading-16/prose-7/2] -/
theorem classes_by_context :
    within [0x61, 0x25CB] = [.no] ∧ within [0x61, 0x25CB] (inContext .other) = [.no] ∧ within [0x61, 0x25CB] (inContext .eastAsian) = [.allowed] ∧ within [0x61, 0x24EA] (inContext .eastAsian) = [.allowed] ∧
    within [0x61, 0x61] (inContext .eastAsian) = [.no] ∧ within [0x4E00, 0x3041] = [.no] ∧ within [0x4E00, 0x3041] smallKana = [.allowed] := by
  decide +kernel

/-- spec 061 FR4: a letter, the wordspace of Ethiopic and its section mark: the first one stays on its line, and the marks are like letters, with a break behind the space that follows them; and U+2013 isn't a hyphen for LB12a, LB20a and
LB21a. [UAX #14: heading-24/prose-3/1 to 3; heading-24/prose-6/1 to 3] -/
theorem visible_dividers :
    within [0x1200, 0x1361, 0x1200] = [.no, .allowed] ∧ within [0x1200, 0x20, 0x1360, 0x1360, 0x1360, 0x20, 0x1200] = [.no, .allowed, .no, .no, .no, .allowed] ∧ reference.lineBreak 0x1360 = .AL ∧
    within [0x61, 0x2013, 0xA0] = [.no, .no] ∧ within [0x61, 0x2010, 0xA0] = [.no, .allowed] ∧ within [0x20, 0x2013, 0x61] = [.allowed, .allowed] ∧ within [0x5D0, 0x2013, 0x61] = [.no, .allowed] := by
  decide +kernel

/-- spec 061 FR4: what ends a line acts by itself, whatever stands around it: behind something that opens, in front of something that closes, and behind a space; and no tailoring of §8.2 changes that, nor adds a member to BK or NL.
[UAX #14: heading-35/requirement-1/1, heading-35/requirement-1/2; heading-65/requirement-1/1, heading-65/requirement-1/2] -/
theorem ends_of_lines_hold :
    let all : List Tailoring := [{}, koreanBySpaces, lettersAnywhere, smallKana, wholeClusters, brahmicWords, inContext .eastAsian]
    (all.all fun tailoring => [0xC, 0x2028, 0x85].all fun c => within [0x28, c, 0x29] tailoring == [.no, .mandatory] && within [0x20, c, 0x300] tailoring == [.no, .mandatory]) = true ∧
    within [0x28, 0x29] = [.no] ∧ within [0x4E00, 0x61, 0x62] {} [some .BK, some .NL, none] = [.mandatory, .mandatory] ∧ within [0xC, 0x61] {} [some .AL] = [.mandatory] := by
  decide +kernel

/-- spec 061 FR4: an object, for which U+FFFC stands, can be divided from what stands around it, unless it says something else of itself: what goes with the one in front, the one behind, or both. [UAX #14: heading-37/prose-2/1, 2, 3] -/
theorem objects_have_places :
    let text := [0x4E00, 0xFFFC, 0x4E00]
    within text = [.allowed, .allowed] ∧ within text {} [none, some .BA] = [.no, .allowed] ∧ within text {} [none, some .BB] = [.allowed, .no] ∧ within text {} [none, some .GL] = [.no, .no] := by
  decide +kernel

/-- spec 061 FR1, FR4: small Kana of both kinds, the halfwidth ones and the sign for a long sound, 61 in all, have CJ, and every other Kana of these blocks that is assigned has ID, NS or CM. [UAX #14: heading-38/requirement-1/1; heading-38/table-1] -/
theorem small_kana :
    Nat.land (classed [.CJ]) (ranges [(0x3040, 0x30FF), (0xFF66, 0xFF9F)]) =
      Nat.lor (points [0x3041, 0x3043, 0x3045, 0x3047, 0x3049, 0x3063, 0x3083, 0x3085, 0x3087, 0x308E, 0x3095, 0x3096, 0x30A1, 0x30A3, 0x30A5, 0x30A7, 0x30A9, 0x30C3, 0x30E3, 0x30E5, 0x30E7, 0x30EE, 0x30F5, 0x30F6, 0x30FC]) (range 0xFF67 0xFF70) ∧
    less (Nat.land (ranges [(0x3040, 0x30FF), (0xFF66, 0xFF9F)]) (less (range 0 0x10FFFF) free)) (classed [.CJ, .ID, .NS, .CM]) = 0 := by
  decide +kernel

/-- spec 061 FR4: a space or U+200B is stronger than what doesn't break, GL: the break is behind the space, and U+00A0 begins the next line. WJ is stronger than a space, and not than U+200B. [UAX #14: heading-48/prose-2/1, 2; heading-79/prose-4; explains: heading-48/prose-2/3, 4] -/
theorem spaces_override_glue :
    within [0x4E00, 0xA0, 0x4E00] = [.no, .no] ∧ within [0x4E00, 0x20, 0xA0, 0x4E00] = [.no, .allowed, .no] ∧ within [0x4E00, 0xA0, 0x200B, 0x4E00] = [.no, .no, .allowed] ∧ within [0x4E00, 0x20, 0x2060, 0x4E00] = [.no, .no, .no] ∧
    within [0x4E00, 0x200B, 0x2060] = [.no, .allowed] := by
  decide +kernel

/-- spec 061 FR4: Hebrew letters: no line ends at a hyphen between one and what isn't one, nor between a solidus and one; and behind LB23 to LB30 each rule has AL and HL alike. The text calls BA a hyphen there, which LB21a has no longer
(`uax14-slips`). [UAX #14: heading-57/prose-3/1 to 4] -/
theorem hebrew_letters :
    within [0x5D0, 0x2D, 0x61] = [.no, .no] ∧ within [0x5D0, 0x2010, 0x4E00] = [.no, .no] ∧ within [0x5D0, 0x2D, 0x5D0] = [.no, .allowed] ∧ within [0x61, 0x2D, 0x61] = [.no, .allowed] ∧ within [0x5D0, 0x7C, 0x61] = [.no, .allowed] ∧
    within [0x31, 0x2F, 0x5D0] = [.no, .no] ∧ within [0x31, 0x2F, 0x61] = [.no, .allowed] ∧
    ((Gen.lineRules.others.filter fun rule => !["LB20a", "LB21a", "LB21b"].contains rule.name).all fun rule => (rule.left ++ rule.right).all fun
      | .one s | .oneOrEnd s | .many s | .pairs s => s.has (withClass .AL (traits reference 0x61)) == s.has (withClass .HL (traits reference 0x61))
      | .atEnd => true) = true := by
  decide +kernel

/-- spec 061 FR4: a line can end behind a solidus, and not in front of a digit: `1/2` and `06/07/99` stay whole. [UAX #14: heading-76/prose-2] -/
theorem solidus_between_digits : within [0x31, 0x2F, 0x32] = [.no, .no] ∧ within [0x30, 0x36, 0x2F, 0x30, 0x37, 0x2F, 0x39, 0x39] = .replicate 7 .no ∧ within [0x61, 0x2F, 0x61] = [.no, .allowed] := by
  decide +kernel

/-- spec 061 FR4: of many spaces a line can only end behind the last one; they stay on the line in front of them, and nobody measures them. [UAX #14: heading-75/prose-2/1, 3, 4] -/
theorem spaces_stay_on_their_line :
    let text := [0x61, 0x61, 0x20, 0x20, 0x20, 0x62, 0x62]
    within text = [.no, .no, .no, .no, .allowed, .no] ∧ ({ db := reference, room := 2 } : Measure).lines text = [[0x61, 0x61, 0x20, 0x20, 0x20], [0x62, 0x62]] ∧ ({ db := reference, room := 6 } : Measure).lines text = [[0x61, 0x61, 0x20, 0x20, 0x20], [0x62, 0x62]] ∧
    ({ db := reference, room := 7 } : Measure).lines text = [text] := by
  decide +kernel

/-- spec 061 FR4: a space with a mark behind it is one grapheme cluster, and the rules part them, unless the tailoring keeps clusters whole. [UAX #14: 8.2/prose-6] -/
theorem a_space_and_a_mark : boundaries reference [0x20, 0x308] = [0, 2] ∧ within [0x20, 0x308] = [.allowed] ∧ within [0x20, 0x308] wholeClusters = [.no] := by
  decide +kernel

/-- The classes of a text by LB1. -/
private def classesOf (text : List Nat) : List LineBreak := text.map (resolved ·)
where resolved (c : Nat) : LineBreak := (traits reference c).lineBreak

/-- spec 061 FR4: the seven numbers that the text has as examples are of the form that it gives, and no line ends inside of one; and a text with a letter is none. [UAX #14: 6.2/prose-68, 6.2/requirement-3] -/
theorem numbers_are_not_divided :
    let numbers := ["$(12.35)", "2,1234", "(12)¢", "12.54¢", ".50", "₹1,00,000.00", "-1/12"].map fun (s : String) => s.toList.map Char.toNat
    numbers.all (fun n => isNumber (classesOf n) && ((lineBreaks reference n).tail.dropLast.all fun own => !isOpportunity own)) = true ∧ isNumber (classesOf [0x61]) = false ∧ isNumber (classesOf [0x24, 0x28]) = false := by
  decide +kernel

/-- The blocks that the table of SA names, but for the end of that of Ahom. -/
private def complexBlocks : Nat :=
  ranges [(0xE00, 0xE7F), (0xE80, 0xEFF), (0x1000, 0x109F), (0x1780, 0x17FF), (0x1950, 0x197F), (0x1980, 0x19DF), (0x1A20, 0x1AAF), (0xA9E0, 0xA9FF), (0xAA60, 0xAA7F), (0xAA80, 0xAADF), (0x11700, 0x1173F)]

/-- spec 061 FR1, FR4: the class SA has what its blocks have of five categories, without what the text gives another class there: a mark above and below, U+1A7F, is the only one of these with CM. It has signs, numbers and punctuation of
these blocks as well, and seven letters that Ahom got behind them (`uax14-slips`). [UAX #14: heading-73/prose-3; heading-73/table-1] -/
theorem complex_scripts :
    less (Nat.land complexBlocks (havingCategory [.Cf, .Lo, .Lm, .Mn, .Mc])) (classed [.SA]) = points [0x1A7F] ∧ reference.lineBreak 0x1A7F = .CM ∧
    less (classed [.SA]) (Nat.land complexBlocks (havingCategory [.Cf, .Lo, .Lm, .Mn, .Mc])) =
      ranges [(0x109E, 0x109F), (0x19DE, 0x19DF), (0x1AA0, 0x1AA6), (0x1AA8, 0x1AAD), (0xAA77, 0xAA79), (0xAADE, 0xAADF), (0x1173A, 0x1173B), (0x1173F, 0x11746)] := by
  decide +kernel

/-- The code points of the scripts that have orthographic syllables by LB28a. -/
private def brahmic : Nat := union (brahmicScripts.map withScript)

/-- spec 061 FR1, FR4: the classes of Brahmic scripts, of every code point of theirs: in front of a base stand the prefixed consonants, AP, and a syllable is joined by a virama or an invisible stacker, VI. No other script has one of the
five classes. [UAX #14: heading-17/requirement-1/1; heading-19/prose-2/1 to 3; heading-20/requirement-1/1; heading-77/prose-2/1; heading-78/prose-2/1, 2] -/
theorem classes_of_brahmic_scripts :
    let brahmic := brahmic
    classed [.AP] = Nat.land brahmic (withIndic [.Consonant_Preceding_Repha, .Consonant_With_Stacker, .Consonant_Prefixed]) ∧ classed [.VI] = Nat.land brahmic (withIndic [.Virama, .Invisible_Stacker]) ∧
    less (classed [.AK, .AS, .AP, .VI, .VF]) brahmic = 0 := by
  decide +kernel

/-- spec 061 FR1, FR4: VF has the two viramas of Batak, which have the value Reordering_Killer and not Pure_Killer (`uax14-slips`); what has that one is CM everywhere, or SA in scripts of that class, but for two letters of Kirat Rai.
[UAX #14: heading-77/prose-2/1, 2; heading-77/prose-3; heading-41/prose-4/2; explains: heading-77/prose-2/3] -/
theorem viramas_at_the_end :
    classed [.VF] = withIndic [.Reordering_Killer] ∧ less (classed [.VF]) (withScript .Batak) = 0 ∧ less (withIndic [.Pure_Killer]) (classed [.CM, .SA]) = points [0x16D6B, 0x16D6C] := by
  decide +kernel

/-- spec 061 FR1, FR4: all decimal digits of Brahmic scripts have AS, and what has AK or AS is a consonant, a vowel by itself or a digit, but for three signs of Grantha; and what has AK can stand behind a virama, and what has AS can't,
which are LB28a's two ways. [UAX #14: heading-17/requirement-1/2, 3; heading-20/requirement-1/2, 3, 4; heading-67/prose-5] -/
theorem bases_of_brahmic_scripts :
    let digits := havingCategory [.Nd]
    within [0x11F12, 0x11F42, 0x11F12] = [.no, .no] ∧ within [0x11F12, 0x11F42, 0x11F50] = [.no, .allowed] ∧ Nat.land brahmic digits = Nat.land (classed [.AS]) digits ∧ less (classed [.AK, .AS]) (withIndic [.Consonant, .Vowel_Independent, .Number]) = points [0x11350, 0x1135E, 0x1135F] := by
  decide +kernel

/-- spec 061 FR1, FR4: marks and controls that the text gives no other class have CM: every mark has CM, or GL, SA, VI or VF, but for a sign of Tibetan that has BA; and every control and format character is of one of the classes that the
text names for one. U+034F is a mark as others, which the rules don't see, and U+3035 goes with the upper half in front of it. [UAX #14: heading-41/prose-4/1; heading-41/requirement-1/1, 3, 4; heading-42/prose-3; heading-42/requirement-1/1, 2;
explains: heading-41/requirement-1/2] -/
theorem marks_and_controls :
    less (havingCategory [.Mc, .Me, .Mn]) (classed [.CM, .GL, .SA, .VI, .VF]) = points [0xF7F] ∧ within [0x61, 0x34F, 0x61] = [.no, .no] ∧ within [0x3033, 0x3035] = [.no] ∧
    less (havingCategory [.Cc, .Cf]) (classed [.CM, .GL, .SA, .BK, .CR, .LF, .NL, .BA, .HH, .ZW, .ZWJ, .WJ, .NU, .AL, .OP, .CL]) = 0 ∧
    less (classed [.CM]) (havingCategory [.Mc, .Me, .Mn, .Cc, .Cf]) = points [0x3035] ∧ [0x34F, 0x3035].map reference.lineBreak = [.CM, .CM] := by
  decide +kernel

/-- spec 061 FR1, FR4: every space but four has BA, which are SPACE itself and three that don't break; every decimal digit has NU, unless it is fullwidth or of a Brahmic script, and NU has 15 other characters, of which the text names two;
and every code point of planes 2 and 3 that is free has ID. [UAX #14: heading-22/prose-1/1; heading-67/prose-3, prose-4, prose-5, prose-6; heading-54/prose-5/1; heading-54/prose-6/1; explains: heading-22/prose-1/2; heading-54/prose-5/2, 3;
heading-54/prose-6/2] -/
theorem spaces_digits_and_ideographs :
    let digits := havingCategory [.Nd]
    let numeric := classed [.NU]
    less (havingCategory [.Zs]) (classed [.BA]) = points [0x20, 0xA0, 0x2007, 0x202F] ∧
    less digits (Nat.lor (classed [.AS]) (having Gen.eastAsianWidthOfClass fun n => EastAsianWidth.ofNat n == .F)) = Nat.land digits numeric ∧
    less numeric digits = ranges [(0x600, 0x605), (0x66B, 0x66C), (0x6DD, 0x6DD), (0x890, 0x891), (0x8E2, 0x8E2), (0x19DA, 0x19DA), (0x110BD, 0x110BD), (0x110CD, 0x110CD)] ∧
    less (Nat.land free (ranges [(0x20000, 0x2FFFD), (0x30000, 0x3FFFD)])) (classed [.ID]) = 0 := by
  decide +kernel

/-- spec 061 FR1, FR4: the blocks that the tables of ID name have ID, but for small Kana (CJ), five signs of Hiragana that only go on with another character (NS and CM), and what isn't assigned there, which has ID in one block and XX in
another one. [UAX #14: heading-54/prose-2/2, 3; heading-54/prose-5/1; heading-54/table-1; heading-55/table-1] -/
theorem blocks_of_ideographs :
    let blocks := ranges [(0x2E80, 0x2FFF), (0x3040, 0x309F), (0x30A2, 0x30FA), (0x3400, 0x4DBF), (0x4E00, 0x9FFF), (0xF900, 0xFAFF), (0x3130, 0x318F)]
    less (Nat.land blocks (less (range 0 0x10FFFF) free)) (classed [.ID, .CJ]) = range 0x3099 0x309E ∧
    less (Nat.land blocks free) (classed [.ID]) = Nat.land (Nat.land blocks free) (classed [.XX]) := by
  decide +kernel

/-- spec 061 FR1, FR4: the letters that stay with the syllable in front of them, finals and signs for a long vowel: those with Lo or Lm in Brahmic scripts that have BA, and the marks of these scripts have CM, or are viramas, but for the
number joiner of Brahmi, which has GL.
[UAX #14: heading-29/requirement-1/1 to 4] -/
theorem letters_behind_syllables :
    Nat.land (classed [.BA]) (havingCategory [.Lo, .Lm]) = ranges [(0xA9CF, 0xA9CF), (0xAA40, 0xAA42), (0xAA44, 0xAA4B), (0x1133D, 0x1133D), (0x1135D, 0x1135D), (0x11EF2, 0x11EF2)] ∧
    less (Nat.land brahmic (havingCategory [.Mn, .Mc])) (classed [.CM, .VI, .VF]) = points [0x1107F] ∧ reference.lineBreak 0x1107F = .GL ∧ within [0x11F12, 0xA9CF, 0x11F12] = [.no, .allowed] := by
  decide +kernel

/-- spec 061 FR1, FR4: the format characters that §5.1 names under AL: the signs in front of numbers, U+06DD and U+110BD have NU, and the others AL (`uax14-slips`). [UAX #14: heading-18/table-2] -/
theorem format_characters :
    (ranges [(0x600, 0x604), (0x6DD, 0x6DD), (0x110BD, 0x110BD)], ranges [(0x70F, 0x70F), (0x2061, 0x2064)]) =
      (let named := ranges [(0x600, 0x604), (0x6DD, 0x6DD), (0x70F, 0x70F), (0x2061, 0x2064), (0x110BD, 0x110BD)]; (Nat.land named (classed [.NU]), Nat.land named (classed [.AL]))) := by
  decide +kernel

/-- spec 061 FR1, FR4: a letter that isn't ambiguous, an ideograph, small Kana, of a script of its own class, Hebrew or a jamo has AL, but for those with the class of a sign: what goes on with the one in front or behind it. AL has five
format characters. [UAX #14: heading-18/prose-3/1, 2; heading-18/table-1; heading-18/prose-6] -/
theorem letters_and_symbols :
    less (havingCategory [.Lu, .Ll, .Lt, .Lm, .Lo, .Sm, .Sk, .So, .Nl, .No, .Pc, .Pd, .Po])
      (classed [.AL, .HL, .AI, .ID, .CJ, .SA, .JL, .JV, .JT, .H2, .H3, .AK, .AS, .AP, .BA, .NS, .BB, .B2, .EB, .EM, .RI, .EX, .IS, .IN, .HH, .HY, .QU, .PR, .PO, .SY, .CB, .CL, .OP, .NU, .GL]) = points [0x3035] ∧
    less (classed [.AL]) (havingCategory [.Lu, .Ll, .Lt, .Lm, .Lo, .Sm, .Sk, .So, .Nl, .No, .Pc, .Pd, .Po]) = points [0x70F, 0x2061, 0x2062, 0x2063, 0x2064] := by
  decide +kernel

end Unicode.Segmentation.LinesTest
