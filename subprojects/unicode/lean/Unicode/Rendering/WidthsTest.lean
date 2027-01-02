import Unicode.Normalization.Forms
import Unicode.Rendering.Widths
import Unicode.Sets

/-!
# What UAX #11 says of the property, held against the data of every code point

Each statement names its sentence. Where a definition is not what the file has, `docs/spec-issues/uax11-slips.md` has the characters, and here they are listed.
-/

namespace Unicode.WidthsTest

open Database

/-- The code points with one of some widths, each as a bit. -/
private def withWidth (values : List EastAsianWidth) : Nat := reference.classesTable.within (Gen.eastAsianWidthOfClass.bits fun n => values.contains (EastAsianWidth.ofNat n))

/-- The code points with one of some types of decomposition, each as a bit. -/
private def withType (values : List DecompositionType) : Nat := reference.classesTable.within (Gen.decompositionTypeOfClass.bits fun n => values.contains (DecompositionType.ofNat n))

/-- The code points with one of some categories, each as a bit. -/
private def withCategory (values : List GeneralCategory) : Nat := reference.classesTable.within (Gen.generalCategoryOfClass.bits fun n => values.contains (GeneralCategory.ofNat n))

/-- Some code points, each as a bit. -/
private def points (all : List Nat) : Nat := all.foldl (fun set c => Nat.lor set (Nat.shiftLeft 1 c)) 0

/-- As many code points from one on, each as a bit. -/
private def range (first count : Nat) : Nat := Nat.shiftLeft (Nat.sub (Nat.pow 2 count) 1) first

/-- spec 061 FR9: UAX #11 §4/prose-3, ED2: of all code points, those with F are those with a compatibility decomposition of type `<wide>`. [UAX #11: 3/requirement-1/1; 4/prose-3/2; explains: 4/prose-3/1] -/
theorem fullwidth_characters : withWidth [.F] = withType [.Wide] := by decide +kernel

/-- spec 061 FR9: UAX #11 §4/prose-5, ED3, and §4/prose-6: those with H are those with one of type `<narrow>`, and U+20A9. The sign of yen has Na. [UAX #11: 3/requirement-1/1; 4/prose-5/2, prose-6/1; explains: 4/prose-5/1, prose-6/2 to 5] -/
theorem halfwidth_characters : withWidth [.H] = Nat.lor (withType [.Narrow]) (points [0x20A9]) ∧ (reference.eastAsianWidth 0xA5, reference.eastAsianWidth 0x20A9) = (.Na, .H) := by decide +kernel

/-- spec 061 FR9: UAX #11 §4/prose-3 and §4/prose-5, what these decompositions lead to: of F always something with Na, but for U+FFE6, which leads to U+20A9; and of H something with W, but for seven signs, U+FFE8 to U+FFEE, which lead to ambiguous ones (`uax11-slips`). [UAX #11: 4/prose-3/2, prose-5/2] -/
theorem counterparts_of_explicit_widths :
    (reference.decompositionMappingTable.check fun c _ => reference.decompositionType c != .Wide || ((reference.mapping? true c).getD []).all (reference.eastAsianWidth · == .Na) || c == 0xFFE6) = true ∧
    reference.mapping? true 0xFFE6 = some [0x20A9] ∧
    (reference.decompositionMappingTable.check fun c _ =>
      reference.decompositionType c != .Narrow || ((reference.mapping? true c).getD []).all (reference.eastAsianWidth · == if 0xFFE8 ≤ c && c ≤ 0xFFEE then .A else .W)) = true := by
  decide +kernel

/-- spec 061 FR9: UAX #11 §4/prose-7, ED4: every ideograph and every symbol that is shown as an emoji by itself has W, but for the 26 regional indicators, which have N; Katakana and the squared words of it have W beside the forms with H. [UAX #11: 4/prose-7/2 to 4; explains: 4/prose-7/1] -/
theorem wide_characters :
    (let emoji := reference.classesTable.within (Gen.isEmojiPresentationOfClass.bits (Nat.beq · 1))
     let indicators := reference.classesTable.within (Gen.isRegionalIndicatorOfClass.bits (Nat.beq · 1))
     Nat.land emoji (Nat.xor emoji (withWidth [.W])) = indicators ∧ indicators = range 0x1F1E6 26 ∧ Nat.land indicators (withWidth [.N]) = indicators) ∧
    (let ideographs := reference.classesTable.within (Gen.isUnifiedIdeographOfClass.bits (Nat.beq · 1)); Nat.land ideographs (withWidth [.W]) = ideographs) ∧
    ([0x3300, 0x30AB, 0xFF76].map reference.eastAsianWidth, reference.mapping? true 0xFF76) = ([.W, .W, .H], some [0x30AB]) := by
  decide +kernel

/-- spec 061 FR9: UAX #11 §4/prose-8, ED5: the characters with Na are 111: all of ASCII that is printed, six signs of Latin-1, and U+2985 and U+2986, each of which has a fullwidth form, and eight brackets, U+27E6 to U+27ED, whose counterparts are the wide ones of U+3008 to U+301B. [UAX #11: 4/prose-8/2 to 4; explains: 4/prose-8/1] -/
theorem narrow_characters :
    withWidth [.Na] = Nat.lor (range 0x20 95) (Nat.lor (points [0xA2, 0xA3, 0xA5, 0xA6, 0xAC, 0xAF, 0x2985, 0x2986]) (range 0x27E6 8)) ∧
    (let forms := (0x3000 :: (List.range 94).map (0xFF01 + ·) ++ [0xFFE0, 0xFFE1, 0xFFE5, 0xFFE4, 0xFFE2, 0xFFE3, 0xFF5F, 0xFF60])
     forms.all (reference.decompositionType · == .Wide) && (forms.map fun c => (reference.mapping? true c).getD []) == ((0x20 :: (List.range 94).map (0x21 + ·) ++ [0xA2, 0xA3, 0xA5, 0xA6, 0xAC, 0xAF, 0x2985, 0x2986]).map ([·]))) = true ∧
    [0x301A, 0x301B, 0x3008, 0x3009, 0x300A, 0x300B, 0x3018, 0x3019].map reference.eastAsianWidth = .replicate 8 .W := by
  decide +kernel

/-- spec 061 FR9: UAX #11 §4/requirement-3, §4.2/requirement-1 and §6.1/prose-1: every code point for private use has A, and so has U+FFFD, the letters of Greek and of Cyrillic that East Asian sets have, and some signs of mathematics. [UAX #11: 4/prose-10/2, requirement-3/1 to 3; explains: 4/prose-10/1, 4] -/
theorem ambiguous_characters :
    (let priv := withCategory [.Co]; Nat.land priv (withWidth [.A]) = priv) ∧ reference.eastAsianWidth 0xFFFD = .A ∧
    [0x391, 0x3A9, 0x3B1, 0x3C9, 0x410, 0x42F, 0x430, 0x44F, 0x2200, 0x221A, 0x222B].map reference.eastAsianWidth = .replicate 11 .A ∧ reference.eastAsianWidth 0x386 = .N := by
  decide +kernel

/-- spec 061 FR9: UAX #11 §4/data-1, §4/requirement-5 and §4/requirement-6: pairs of a case, and canonically equivalent characters, can have different widths. [UAX #11: 4/requirement-4, requirement-5/1, 2, requirement-6/6, 7; explains: 4/requirement-6/1, 3 to 5] -/
theorem widths_of_equivalents :
    (reference.eastAsianWidth 0x1D4, reference.eastAsianWidth 0x1D3, reference.lowercaseMapping 0x1D3) = (.A, .N, [0x1D4]) ∧
    (reference.eastAsianWidth 0x212B, reference.eastAsianWidth 0xC5, reference.mapping? false 0x212B) = (.A, .N, some [0xC5]) ∧
    (reference.mapping? false 0xC5, reference.eastAsianWidth 0x41) = (some [0x41, 0x30A], .Na) := by
  decide +kernel

/-- spec 061 FR9: UAX #11 §6.1/prose-2 to §6.1/prose-6: of the code points that are not assigned, those of the blocks for ideographs have W, which are U+F900 to U+FAFF, and both planes of ideographs without their last two code points, and no other ones; the rest has N, in Hangul and among the
emoji too. Before those, the data has some for ideographs in the first plane, where none is free any more. [UAX #11: 6.1/prose-2/1, 2, prose-3, prose-4, prose-5] -/
theorem unassigned_characters :
    (let free := withCategory [.Cn]
     Nat.land free (withWidth [.W]) = Nat.land free (Nat.lor (range 0xF900 0x200) (Nat.lor (range 0x20000 0xFFFE) (range 0x30000 0xFFFE))) ∧
     Nat.land free (withWidth [.N, .W]) = free) ∧
    [0xFA6E, 0x2FFFD, 0x3FFFD, 0x2FFFE, 0x3FFFF, 0x378, 0xD7FF].map reference.eastAsianWidth = [.W, .W, .W, .N, .N, .N, .N] ∧
    Nat.land (withCategory [.Cn]) (Nat.lor (range 0x3400 0x19C0) (range 0x4E00 0x5200)) = 0 := by
  decide +kernel

/-- spec 061 FR9: UAX #11 §3/prose-2, §4/prose-14 and §5/requirement-1: a character of each of the six values in an East Asian text, in another one, and where nothing is known. Only the one with A depends on it, and is narrow where nothing is known. [UAX #11: 3/requirement-1/2, 3, prose-2/1, 2; 4/prose-10/3, requirement-6/2; 4.2/prose-1/2; 5/requirement-1/1, 2] -/
theorem resolved_widths :
    [0xFF21, 0x3042, 0xFF76, 0x41, 0x5D0, 0x3B1].map (fun c => (reference.eastAsianWidth c, [WidthContext.eastAsian, .other, .unknown].map (reference.isWide c ·))) =
      [(.F, [true, true, true]), (.W, [true, true, true]), (.H, [false, false, false]), (.Na, [false, false, false]), (.N, [false, false, false]), (.A, [true, false, false])] := by
  decide +kernel

/-- spec 061 FR9: UAX #11 §4.3/requirement-1 and §5/requirement-2: a quotation mark with a selector has the width that the sequence asks for, whatever is around it; a selector behind another character says nothing, and the standard has each of the eight sequences. [UAX #11: 4.3/requirement-1/1 to 3; 5/requirement-2/1 to 3] -/
theorem widths_of_variations :
    (reference.isWide 0x201C .eastAsian (some 0xFE00), reference.isWide 0x201C .other (some 0xFE01), reference.isWide 0x201C .eastAsian (some 0x41), reference.isWide 0x3B1 .other (some 0xFE01)) = (false, true, true, false) ∧
    ([0x2018, 0x2019, 0x201C, 0x201D].all fun c => reference.eastAsianWidth c == .A && [0xFE00, 0xFE01].all fun s => reference.variation? c s == some (.glyph none)) = true := by
  decide +kernel

end Unicode.WidthsTest
