import Unicode.Database
import Unicode.Normalization.Forms
import Unicode.Properties.PointSets

/-!
# The names, the values and the types of properties, by UAX #44 §5

Each statement names its sentence or its table. Where the annex says what the files don't have, `docs/spec-issues/uax44-slips.md` says so.
-/

namespace Unicode.PropertyNamesTest

open Database PointSets

/-! ## Names of properties and of values (§5.1, §5.7, §5.8) -/

/-- spec 061 FR1: UAX #44 §5.1/table-1: the properties here are those of the table, but for eleven that `docs/open-points.md` and spec 061 FR18 leave out, which are names, sources and descriptions of characters, and those that the table calls deprecated or obsolete. [UAX #44: 2/requirement-1/1, requirement-2; explains: 2/requirement-1/2; Unicode Standard: 3.5.1/prose-3, prose-15/1; 3.5.5/requirement-1/1, 3 to 5; 3.5.9/prose-5/1; explains: 3.5.5/requirement-1/2, 6; 3.5.9/prose-5/2] -/
theorem properties_by_table_7 :
    let names := ["Ideographic", "Extended_Pictographic", "Alphabetic", "Other_Alphabetic", "Diacritic", "Changes_When_NFKC_Casefolded", "Changes_When_Casefolded", "Changes_When_Casemapped", "Bidi_Mirrored", "Cased",
      "Changes_When_Titlecased", "Changes_When_Uppercased", "Changes_When_Lowercased", "Deprecated", "Soft_Dotted", "NFKC_Casefold", "NFKC_Simple_Casefold", "Grapheme_Extend", "Other_Grapheme_Extend", "White_Space",
      "Pattern_White_Space", "Age", "Case_Ignorable", "Numeric_Type", "Hangul_Syllable_Type", "Joining_Type", "Decomposition_Type", "Bidi_Paired_Bracket_Type", "Grapheme_Base", "Emoji_Modifier_Base", "Uppercase",
      "Other_Uppercase", "Lowercase", "Other_Lowercase", "Numeric_Value", "ID_Continue", "XID_Continue", "Other_ID_Continue", "ID_Compat_Math_Continue", "Case_Folding", "Simple_Case_Folding", "Titlecase_Mapping",
      "Simple_Titlecase_Mapping", "Uppercase_Mapping", "Simple_Uppercase_Mapping", "Lowercase_Mapping", "Simple_Lowercase_Mapping", "Decomposition_Mapping", "Unified_Ideograph", "Equivalent_Unified_Ideograph",
      "Bidi_Mirroring_Glyph", "Dash", "Math", "Other_Math", "East_Asian_Width", "Emoji", "Word_Break", "Sentence_Break", "Line_Break", "Grapheme_Cluster_Break", "Indic_Conjunct_Break", "NFC_Quick_Check",
      "NFKC_Quick_Check", "NFD_Quick_Check", "NFKD_Quick_Check", "Block", "Modifier_Combining_Mark", "Prepended_Concatenation_Mark", "Quotation_Mark", "Radical", "Sentence_Terminal", "Bidi_Control", "Join_Control",
      "Composition_Exclusion", "Full_Composition_Exclusion", "Vertical_Orientation", "Emoji_Presentation", "Terminal_Punctuation", "Logical_Order_Exception", "Joining_Group", "Extender", "Emoji_Modifier",
      "Regional_Indicator", "IDS_Unary_Operator", "IDS_Binary_Operator", "IDS_Trinary_Operator", "Variation_Selector", "Script_Extensions", "Canonical_Combining_Class", "Bidi_Class", "Bidi_Paired_Bracket", "Hex_Digit",
      "ASCII_Hex_Digit", "Emoji_Component", "Default_Ignorable_Code_Point", "Other_Default_Ignorable_Code_Point", "Noncharacter_Code_Point", "Script", "ID_Start", "XID_Start", "Other_ID_Start", "ID_Compat_Math_Start",
      "Pattern_Syntax", "Indic_Syllabic_Category", "Indic_Positional_Category", "General_Category"]
    names.all (fun name => (property? name).isSome) = true ∧ names.length = 106 ∧ properties.length = 106 ∧ properties.all (fun p => p.names.any names.contains) = true := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.7.1/prose-4, §5.7.1/table-1 and §5.7.1/requirement-3: both names of each of the thirty simple values and of the eight groups, in the order of the table; and the members of each group. [UAX #44: 5.7.1/prose-4/2, requirement-3/1 to 3; explains: 5.7.1/prose-4/1] -/
theorem categories_by_table_12 :
    let rows : List (GeneralCategory × String × String) := [(.Lu, "Lu", "Uppercase_Letter"), (.Ll, "Ll", "Lowercase_Letter"), (.Lt, "Lt", "Titlecase_Letter"), (.LC, "LC", "Cased_Letter"), (.Lm, "Lm", "Modifier_Letter"), (.Lo, "Lo", "Other_Letter"),
      (.L, "L", "Letter"), (.Mn, "Mn", "Nonspacing_Mark"), (.Mc, "Mc", "Spacing_Mark"), (.Me, "Me", "Enclosing_Mark"), (.M, "M", "Mark"), (.Nd, "Nd", "Decimal_Number"), (.Nl, "Nl", "Letter_Number"), (.No, "No", "Other_Number"), (.N, "N", "Number"),
      (.Pc, "Pc", "Connector_Punctuation"), (.Pd, "Pd", "Dash_Punctuation"), (.Ps, "Ps", "Open_Punctuation"), (.Pe, "Pe", "Close_Punctuation"), (.Pi, "Pi", "Initial_Punctuation"), (.Pf, "Pf", "Final_Punctuation"), (.Po, "Po", "Other_Punctuation"),
      (.P, "P", "Punctuation"), (.Sm, "Sm", "Math_Symbol"), (.Sc, "Sc", "Currency_Symbol"), (.Sk, "Sk", "Modifier_Symbol"), (.So, "So", "Other_Symbol"), (.S, "S", "Symbol"), (.Zs, "Zs", "Space_Separator"), (.Zl, "Zl", "Line_Separator"),
      (.Zp, "Zp", "Paragraph_Separator"), (.Z, "Z", "Separator"), (.Cc, "Cc", "Control"), (.Cf, "Cf", "Format"), (.Cs, "Cs", "Surrogate"), (.Co, "Co", "Private_Use"), (.Cn, "Cn", "Unassigned"), (.C, "C", "Other")]
    rows.length = (Named.all (α := GeneralCategory)).length ∧ rows.all (fun (value, short, long) => (Named.names value).take 2 == [short, long]) = true ∧
    -- A group has the simple values whose short names begin as its own does, and the letters with a case are three of them.
    rows.all (fun (value, short, _) => value.members == if value == .LC then [.Lu, .Ll, .Lt] else if short.length == 1 then (rows.filter fun (_, other, _) => other.length == 2 && other != "LC" && other.startsWith short).map (·.1) else [value]) = true := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.7.1/table-1, the rows that name code points, and §5.7.1/requirement-3, the last sentence: U+2028 alone has Zl and U+2029 alone Zp; controls are those of C0 and C1, surrogates are D800 to DFFF, and no code point has a group. [UAX #44: 5.7.1/requirement-3/4] -/
theorem categories_of_all_code_points :
    havingCategory [.Zl] = points [0x2028] ∧ havingCategory [.Zp] = points [0x2029] ∧ havingCategory [.Cc] = ranges [(0, 0x1F), (0x7F, 0x9F)] ∧ havingCategory [.Cs] = range 0xD800 0xDFFF ∧ havingCategory [.Co] = ranges [(0xE000, 0xF8FF), (0xF0000, 0xFFFFD), (0x100000, 0x10FFFD)] ∧
    havingCategory [.LC, .L, .M, .N, .P, .S, .Z, .C] = 0 ∧ [0x2028, 0x2029, 0x85, 0xD800, 0xE000, 0x41].map reference.generalCategory = [.Zl, .Zp, .Cc, .Cs, .Co, .Lu] := by
  decide +kernel

/-- spec 061 FR1, FR3: UAX #44 §5.7.2/prose-1 and §5.7.2/table-1: both names of each of the 23 values, and the code points that the table names: the nine with a value of their own, the separators of paragraphs and segments, and the signs of numbers. [UAX #9: 3.1.1/prose-1/1, 3; UAX #44: 5.7.2/prose-1/2; explains: 5.7.2/prose-1/1] -/
theorem bidi_classes_by_table_13 :
    (let rows : List (BidiClass × String × String) := [(.L, "L", "Left_To_Right"), (.R, "R", "Right_To_Left"), (.AL, "AL", "Arabic_Letter"), (.EN, "EN", "European_Number"), (.ES, "ES", "European_Separator"), (.ET, "ET", "European_Terminator"), (.AN, "AN", "Arabic_Number"),
      (.CS, "CS", "Common_Separator"), (.NSM, "NSM", "Nonspacing_Mark"), (.BN, "BN", "Boundary_Neutral"), (.B, "B", "Paragraph_Separator"), (.S, "S", "Segment_Separator"), (.WS, "WS", "White_Space"), (.ON, "ON", "Other_Neutral"), (.LRE, "LRE", "Left_To_Right_Embedding"),
      (.LRO, "LRO", "Left_To_Right_Override"), (.RLE, "RLE", "Right_To_Left_Embedding"), (.RLO, "RLO", "Right_To_Left_Override"), (.PDF, "PDF", "Pop_Directional_Format"), (.LRI, "LRI", "Left_To_Right_Isolate"), (.RLI, "RLI", "Right_To_Left_Isolate"),
      (.FSI, "FSI", "First_Strong_Isolate"), (.PDI, "PDI", "Pop_Directional_Isolate")]
     rows.length = (Named.all (α := BidiClass)).length ∧ rows.all (fun (value, short, long) => Named.names value == [short, long]) = true) ∧
    ([(BidiClass.LRE, 0x202A), (.LRO, 0x202D), (.RLE, 0x202B), (.RLO, 0x202E), (.PDF, 0x202C), (.LRI, 0x2066), (.RLI, 0x2067), (.FSI, 0x2068), (.PDI, 0x2069)].all fun (value, c) => having Gen.bidiClassOfClass (fun n => BidiClass.ofNat n == value) == points [c]) = true ∧
    having Gen.bidiClassOfClass (fun n => BidiClass.ofNat n == .B) = points [0xA, 0xD, 0x1C, 0x1D, 0x1E, 0x85, 0x2029] ∧ having Gen.bidiClassOfClass (fun n => BidiClass.ofNat n == .S) = points [0x9, 0xB, 0x1F] ∧
    [0x30, 0x6F0, 0x660, 0x2B, 0x2D, 0x24, 0x2C, 0x3A, 0x2F, 0x300, 0x20, 0x21, 0x41, 0x5D0, 0x627].map reference.bidiClass = [.EN, .EN, .AN, .ES, .ES, .ET, .CS, .CS, .CS, .NSM, .WS, .ON, .L, .R, .AL] := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.7.3/table-1 and §5.7.3/prose-2: the sixteen tags of compatibility mappings, each with a character that has it, and a canonical mapping, which has none. [UAX #44: 5.7.3/prose-2/1 to 4, requirement-1/3] -/
theorem types_by_table_14 :
    [0x210C, 0xA0, 0xFB54, 0xFB55, 0xFB51, 0xFB50, 0x2460, 0xB2, 0x2082, 0x2025, 0xFF01, 0xFF76, 0xFE50, 0x3300, 0xBC, 0x132, 0xC5].map (fun c => (reference.decompositionType c, (reference.mapping? true c).isSome, (reference.mapping? false c).isSome)) =
      [(.Font, true, false), (.Nobreak, true, false), (.Initial, true, false), (.Medial, true, false), (.Final, true, false), (.Isolated, true, false), (.Circle, true, false), (.Super, true, false), (.Sub, true, false), (.Compat, true, false), (.Wide, true, false),
        (.Narrow, true, false), (.Small, true, false), (.Square, true, false), (.Fraction, true, false), (.Compat, true, false), (.Canonical, true, true)] ∧
    reference.decompositionType 0xFE30 = .Vertical ∧ (Named.all (α := DecompositionType)).length = 18 := by
  decide +kernel

/-- spec 061 FR1, FR2: UAX #44 §5.7.4/prose-1, §5.7.4/table-1, §5.7.4/prose-5, §5.8.2/prose-3 and §5.11.2/prose-1: the long names of combining classes by the table, where it has one, and none for its five rows without; the classes of fixed positions have names of their numbers. No class is above 254. [UAX #44: 5.7.4/prose-1/2 to 4, prose-5/1; 5.8.2/prose-3/3 to 5; 5.11.2/prose-1/1 to 4, prose-2/3; explains: 5.7.4/prose-1/1; 5.8.2/prose-3/1, 2; Unicode Standard: 3.11.2/prose-2] -/
theorem combining_classes_by_table_15 :
    (let names (n : Nat) : List String := ((property? "ccc").map (·.values.getD n [])).getD []
     [(0, "Not_Reordered"), (1, "Overlay"), (6, "Han_Reading"), (7, "Nukta"), (8, "Kana_Voicing"), (9, "Virama"), (10, "CCC10"), (200, "Attached_Below_Left"), (202, "Attached_Below"), (214, "Attached_Above"), (216, "Attached_Above_Right"), (218, "Below_Left"), (220, "Below"),
       (222, "Below_Right"), (224, "Left"), (226, "Right"), (228, "Above_Left"), (230, "Above"), (232, "Above_Right"), (233, "Double_Below"), (234, "Double_Above"), (240, "Iota_Subscript")].all (fun (n, name) => (names n).getLast? == some name && (names n).head? == some (toString n)) ∧
      [199, 204, 208, 210, 212].map names = .replicate 5 [] ∧ names 230 = ["230", "A", "Above"] ∧ names 133 = ["133", "CCC133", "CCC133"]) ∧
    Gen.canonicalCombiningClassOfClass.bits (Nat.blt 254 ·) = 0 := by
  decide +kernel

/-- The type of a property by table 8 of UAX #44, seen in the value of one of its characters; a property that two files make has both. -/
private def typeOf (p : Property) : String := match p.value reference 0x41 with
  | .binary _ => "B"
  | .named _ => if p.names.any ["Age", "Block", "Script"].contains then "C" else if p.names.contains "ccc" then "N" else "E"
  | .set _ => "M"
  | .number _ => "N"
  | .points _ => "S"

/-- spec 061 FR1: UAX #44 §5.2/table-1, §5.2/prose-6 to §5.2/prose-11, and the second column of §5.3/table-1: the types of the properties: 3 catalogs, 21 enumerations, two that are numbers, one with sets, 14 of text, and 65 binary ones. A binary one has two values, and one of text none with a name. [UAX #44: 5.2/prose-6/1, 2, prose-7, prose-8, prose-9; 5.3/table-1; 5.9.3/requirement-1/2; Unicode Standard: 3.5.2/prose-3/1] -/
theorem types_by_table_8 :
    let of (type : String) := (properties.filter (typeOf · == type)).map fun p => p.names.getD 1 ""
    of "C" = ["Age", "Block", "Script"] ∧ (of "E").length = 21 ∧ of "N" = ["Numeric_Value", "Canonical_Combining_Class"] ∧ of "M" = ["Script_Extensions"] ∧ (of "S").length = 14 ∧ (of "B").length = 65 ∧
    ["Joining_Type", "Joining_Group", "Bidi_Paired_Bracket_Type", "East_Asian_Width", "Hangul_Syllable_Type", "Indic_Positional_Category", "Indic_Syllabic_Category", "Line_Break", "Grapheme_Cluster_Break", "Sentence_Break", "Word_Break", "Vertical_Orientation", "Indic_Conjunct_Break",
      "NFD_Quick_Check", "NFKD_Quick_Check", "NFC_Quick_Check", "NFKC_Quick_Check", "General_Category", "Bidi_Class", "Numeric_Type", "Decomposition_Type"].all (of "E").contains = true ∧
    ["Bidi_Paired_Bracket", "Bidi_Mirroring_Glyph", "Simple_Case_Folding", "Case_Folding", "Equivalent_Unified_Ideograph", "Uppercase_Mapping", "Lowercase_Mapping", "Titlecase_Mapping", "NFKC_Casefold", "NFKC_Simple_Casefold", "Simple_Uppercase_Mapping", "Simple_Lowercase_Mapping",
      "Simple_Titlecase_Mapping", "Decomposition_Mapping"].all (of "S").contains = true ∧
    (properties.all fun p => (typeOf p != "B" || p.values.length == 2) && (typeOf p != "S" || p.values.isEmpty)) = true := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.11.2/prose-2: no character has the class 133. [UAX #44: 5.11.2/prose-2/1, 2] -/
theorem no_character_has_class_133 : having Gen.canonicalCombiningClassOfClass (Nat.beq · 133) = 0 ∧ having Gen.canonicalCombiningClassOfClass (Nat.beq · 132) ≠ 0 ∧ reference.canonicalCombiningClass 0xF74 = 132 := by decide +kernel

/-- spec 061 FR12: UAX #44 §5.8/requirement-1, §5.8/requirement-2, §5.8.1/prose-1 and §5.8.2/requirement-1: each property has two names at least, the short one first, and so has each value; where the two are the same, as for Emoji, it is there twice and counts once. [UAX #44: 5.8/requirement-1/1 to 3, requirement-2/1 to 3; 5.8.1/prose-1/1 to 3; 5.8.2/requirement-1/1 to 3; Unicode Standard: 3.5.9/prose-4/1, 3, 4, prose-9/1; explains: 3.5.9/prose-4/2] -/
theorem names_come_in_pairs :
    (properties.all fun p => 2 ≤ p.names.length && p.values.all fun names => names.isEmpty || 2 ≤ names.length) = true ∧
    [property? "gc", property? "Emoji", property? "White_Space"].map (·.map (·.names)) = [some ["gc", "General_Category"], some ["Emoji", "Emoji"], some ["WSpace", "White_Space", "space"]] := by
  decide +kernel

/-- A number for some letters. Two names with other numbers are others; these two factors give no two names here the same one. -/
private def keyOf (name : List Char) : Nat := name.foldl (fun n c => Nat.mod (Nat.add (Nat.mul n 31) c.toNat) 262147) 0

/-- Whether the numbers of some names are all others, and none is in a set: for each pair of names the kernel would need too much memory. -/
private def haveOwnKeys : (seen : Nat) → (names : List (List Char)) → Bool
  | _, [] => true
  | seen, name :: rest => !isIn seen (keyOf name) && haveOwnKeys (Nat.lor seen (Nat.shiftLeft 1 (keyOf name))) rest

private theorem nodup_of_haveOwnKeys {seen : Nat} {names : List (List Char)} (h : haveOwnKeys seen names = true) : names.Nodup ∧ ∀ name ∈ names, seen.testBit (keyOf name) = false := by
  induction names generalizing seen with
  | nil => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | cons name rest ih =>
    rw [haveOwnKeys, Bool.and_eq_true, Bool.not_eq_true', isIn_eq] at h
    obtain ⟨hr, hs⟩ := ih h.2
    have bit (i : Nat) : (Nat.lor seen (Nat.shiftLeft 1 (keyOf name))).testBit i = (seen.testBit i || decide (keyOf name = i)) := by
      show (seen ||| 1 <<< keyOf name).testBit i = _
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, hr⟩, fun other hm => ?_⟩
    · have := hs _ hm
      rw [bit, decide_eq_true rfl, Bool.or_true] at this; cases this
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact h.1
      · have := hs _ hm
        rw [bit, Bool.or_eq_false_iff] at this; exact this.1

/-- What counts of the names of a property or of a value: one that it has twice counts once. -/
private def own (names : List String) : List (List Char) := (names.map looseName).eraseDups

/-- spec 061 FR12: UAX #44 §5.8.1/prose-4, §5.8.2/requirement-2 and §5.9.3/requirement-2: no name leads to two properties, and none to two values of one, even where only what loose matching looks at counts, and a first `is` doesn't; but one name can be that of a property and that of a value of another one, as `Sc`, and
all binary ones have the same four. [UAX #44: 5.8.1/prose-4/1, 2; 5.8.2/requirement-2/1 to 7; 5.9.3/requirement-2/1; Unicode Standard: 3.5.9/prose-2, prose-7, prose-11/1 to 3] -/
theorem names_are_unique :
    (properties.flatMap fun p => own p.names).Nodup ∧ (∀ p ∈ properties, (p.values.flatMap own).Nodup) ∧
    ((propertyByLooseName? "Sc").map (·.names), (property? "gc").bind (·.place? "Sc") |>.isSome) = (some ["sc", "Script"], true) ∧
    (properties.filter fun p => p.place? "Y" |>.isSome).length = 69 := by
  have h : (properties.all fun p => haveOwnKeys 0 (p.values.flatMap own)) = true := by decide +kernel
  exact ⟨(nodup_of_haveOwnKeys (seen := 0) (by decide +kernel)).1, fun p hp => (nodup_of_haveOwnKeys (List.all_eq_true.1 h p hp)).1, by decide +kernel, by decide +kernel⟩

/-- spec 061 FR12: UAX #44 §5.9.3/requirement-2: of all names two begin with `is` after loose matching has done its part: one of Decomposition_Type, that is its `Iso`, and one of Line_Break, that is all of it and is no prefix. [UAX #44: 5.9.3/requirement-2/2 to 5] -/
theorem names_that_begin_with_is :
    (properties.flatMap fun p => (p.names ++ p.values.flatten).filter fun name => (name.toList.take 2).map Char.toLower == ['i', 's']) = ["IS", "Iso", "Isolated", "iso", "IS"] ∧
    (looseName "IS", looseName "Iso", Named.ofLooseName? LineBreak "lbIS", Named.ofLooseName? LineBreak "is") = (['i', 's'], ['o'], none, some .IS) := by
  decide +kernel

/-- spec 061 FR12: UAX #44 §5.8/prose-3: names are of ASCII letters, digits and underscores, but for that of one block, which has a hyphen, and for the numbers of versions, which have a dot (`uax44-slips`). [UAX #44: 5.8/prose-3/1] -/
theorem names_are_identifiers :
    ((properties.flatMap fun p => (p.names ++ p.values.flatten).filter fun name => !name.toList.all fun c => c.isAlphanum || c == '_').filter fun name => !name.toList.all fun c => c.isDigit || c == '.') = ["Arabic_Presentation_Forms-A"] := by
  decide +kernel

/-- spec 061 FR12: UAX #44 §5.8.2/table-1 and §5.11.1/data-3: a binary value is called by four names each. [UAX #44: 5.2/prose-8; 5.8.2/requirement-1/4, requirement-2/3; Unicode Standard: 3.5.4/requirement-2/1, 2] -/
theorem names_of_binary_values : (Named.names true, Named.names false) = (["Y", "Yes", "T", "True"], ["N", "No", "F", "False"]) ∧ (property? "Alpha").bind (·.place? "True") = some 1 := by decide +kernel

/-- spec 061 FR1, FR9: UAX #44 §5.7.6/prose-2, §5.7.6/requirement-1, §5.7.6/prose-3 and §5.8.2/prose-5: a value of Script_Extensions is a set of scripts: that of U+0640 has the eight that the annex lists and a ninth one (`uax44-slips`). The set has no name, and each script in it has those of Script. [UAX #44: 5.7.6/requirement-1/2, prose-2/1, 2, data-2; 5.8.2/prose-5/1, 2; explains: 5.7.6/requirement-1/1, 3, 4; Unicode Standard: 3.5.4/requirement-5/2; explains: 3.5.4/requirement-5/3] -/
theorem sets_of_scripts :
    (reference.scriptExtensions 0x640).map (fun s => (Named.names s).headD "") = ["Adlm", "Arab", "Mand", "Mani", "Ougr", "Phlp", "Rohg", "Sogd", "Syrc"] ∧
    (property? "Script_Extensions").map (·.value reference 0x640) = some (.set ((reference.scriptExtensions 0x640).map Script.ctorIdx)) ∧ (property? "Script_Extensions").map (·.values) = (property? "Script").map (·.values) ∧
    (property? "Script").map (·.value reference 0x640) = some (.named Script.Common.ctorIdx) ∧ reference.scriptExtensions 0x41 = [.Latin] := by
  decide +kernel

/-- spec 061 FR1: UAX #44 §5.11.1/data-1 and §5.11.1/data-2: all names of the values of East_Asian_Width, and no others. -/
theorem names_of_widths : (Named.all (α := EastAsianWidth)).map (·.2) = [["A", "Ambiguous"], ["F", "Fullwidth"], ["H", "Halfwidth"], ["N", "Neutral"], ["Na", "Narrow"], ["W", "Wide"]] := by decide +kernel

/-- spec 061 FR1: UAX #44 §2.3.1/requirement-4: a value that no code point has: Katakana_Or_Hiragana of Script; of this property it is the only one. [UAX #44: 2.3.1/requirement-4/1, 4; explains: 2.3.1/requirement-4/2, 3] -/
theorem values_without_characters :
    (let used := (List.range 8192).foldl (fun set k => Nat.lor set (Nat.shiftLeft 1 (Gen.scriptOfClass.get k))) 0
     (Named.all (α := Script)).filter (fun (value, _) => !used.testBit value.ctorIdx) |>.map (·.1)) = [.Katakana_Or_Hiragana] := by
  decide +kernel

end Unicode.PropertyNamesTest
