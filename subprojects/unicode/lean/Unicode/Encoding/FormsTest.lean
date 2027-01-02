import Unicode.Encoding.Schemes

/-!
# Encoding forms and schemes: the tables and examples of chapter 3

Tables 3-4 to 3-13 of the Unicode Standard and the sequences that §3.9 and §3.10 name, each with the number of its sentence or its table. They were written from the text before any program had run on them (spec 006 DEC-27).
-/

namespace Unicode.EncodingTest

open EncodingForm

/-! ## Surrogates and scalar values (§3.8, §3.9) -/

/-- spec 061 FR15: D71 to D76, §3.8/prose-1 to §3.8/prose-4, §3.8/prose-7, §3.9/prose-2 and §3.9/prose-3: the ends of each range and what stands next to them, and the two units of a pair in both orders. [Unicode Standard: 3.2.1/requirement-1; 3.8/prose-1, prose-2, prose-3, prose-4, prose-7; 3.9/prose-2, prose-3] -/
theorem surrogates :
    [0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000].map (fun c => (isHighSurrogate c, isLowSurrogate c, isScalarValue c)) = [(false, false, true), (true, false, false), (true, false, false), (false, true, false), (false, true, false), (false, false, true)] ∧
    [0, 0x10FFFF, 0x110000].map isScalarValue = [true, true, false] ∧ [(0xD800, 0xDF02), (0xDF02, 0xD800), (0xD800, 0xD800), (0x4D, 0xDF02)].map (fun (a, b) => isSurrogatePair a b) = [true, false, false, false] := by
  decide +kernel

/-! ## Code unit sequences -/

/-- Table 3-4, its four code points with their sequences in UTF-32, UTF-16 and UTF-8. -/
private def table34 : List (Nat × List Nat × List Nat × List Nat) := [(0x4D, [0x4D], [0x4D], [0x4D]), (0x430, [0x430], [0x430], [0xD0, 0xB0]), (0x4E8C, [0x4E8C], [0x4E8C], [0xE4, 0xBA, 0x8C]), (0x10302, [0x10302], [0xD800, 0xDF02], [0xF0, 0x90, 0x8C, 0x82])]

/-- spec 061 FR15: D79, §3.9/table-1, §3.9.1/prose-2, §3.9.2/prose-2 and §3.9.3/prose-2: each row of the table in both directions, and its four code points as one text. [Unicode Standard: 3.9/prose-10, table-1; 3.9.1/prose-1, prose-2; 3.9.2/prose-2; 3.9.3/prose-2] -/
theorem examples_of_table_3_4 :
    table34.all (fun (c, u32, u16, u8) => [(utf32, u32), (utf16, u16), (utf8, u8)].all fun (form, units) => form.encodeValue c == units && form.decode? units == some [c]) = true ∧
    [(utf32, [0x4D, 0x430, 0x4E8C, 0x10302]), (utf16, [0x4D, 0x430, 0x4E8C, 0xD800, 0xDF02]), (utf8, [0x4D, 0xD0, 0xB0, 0xE4, 0xBA, 0x8C, 0xF0, 0x90, 0x8C, 0x82])].all (fun (form, units) =>
      form.encode? [0x4D, 0x430, 0x4E8C, 0x10302] == some units && form.decode? units == some [0x4D, 0x430, 0x4E8C, 0x10302] && form.isWellFormed units) = true := by
  decide +kernel

/-- spec 061 FR15: §3.9/requirement-5, D91, D92 and tables 3-5 and 3-6, at the ends of each of their rows: how many units there are, a noncharacter and a code point without a character, which have a sequence, and a surrogate, which has none. [Unicode Standard: 3.9/requirement-5/1, 2; 3.9.2/prose-1; 3.9.3/prose-1] -/
theorem ends_of_the_rows :
    [0, 0x7F, 0x80, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF].map utf8.encodeValue =
      [[0], [0x7F], [0xC2, 0x80], [0xDF, 0xBF], [0xE0, 0xA0, 0x80], [0xEF, 0xBF, 0xBF], [0xF0, 0x90, 0x80, 0x80], [0xF4, 0x8F, 0xBF, 0xBF]] ∧
    [0xFFFF, 0x10000, 0x103FF, 0x10400, 0x10FFFF].map utf16.encodeValue = [[0xFFFF], [0xD800, 0xDC00], [0xD800, 0xDFFF], [0xD801, 0xDC00], [0xDBFF, 0xDFFF]] ∧
    [utf8, utf16, utf32].all (fun form => (form.encode? [0xFFFE, 0x378]).isSome && form.encode? [0x41, 0xD800] == none) = true := by
  decide +kernel

/-- The bits of a number by the letters of a pattern, from the left. -/
private def lettersOf (pattern : List Char) (c : Nat) : List (Char × Bool) := (pattern.reverse.zipIdx.map fun (letter, i) => (letter, c.testBit i)).reverse

/-- A pattern with its letters' bits in their places, as a number: each letter takes the next bit that it has. -/
private def fill (pattern : List Char) (bits : List (Char × Bool)) : Nat × List (Char × Bool) :=
  pattern.foldl (init := (0, bits)) fun (n, bits) letter => match letter with
    | '0' => (2 * n, bits)
    | '1' => (2 * n + 1, bits)
    | letter => (2 * n + (if (bits.lookup letter).getD false then 1 else 0), bits.eraseP (·.1 == letter))

/-- The numbers that some patterns have with the letters of another one. -/
private def fillAll (patterns : List String) (bits : List (Char × Bool)) : List Nat := (patterns.foldl (init := ([], bits)) fun (all, bits) pattern => let (n, bits) := fill pattern.toList bits; (all ++ [n], bits)).1

/-- Table 3-6 as it is printed: the bits of a scalar value and of its bytes, with the last value of each row. -/
private def table36 : List (Nat × String × List String) := [(0x7F, "000000000xxxxxxx", ["0xxxxxxx"]), (0x7FF, "00000yyyyyxxxxxx", ["110yyyyy", "10xxxxxx"]), (0xFFFF, "zzzzyyyyyyxxxxxx", ["1110zzzz", "10yyyyyy", "10xxxxxx"]),
  (0x10FFFF, "000uuuuuzzzzyyyyyyxxxxxx", ["11110uuu", "10uuzzzz", "10yyyyyy", "10xxxxxx"])]

/-- Of each row the first value and the last one, and what is more than the first one and less than the last one by each power of 2 that fits: so each letter of the row is 0 and 1. That every scalar value has the same units in another program, the suite `unicode/forms` asks. -/
private def someValues : List Nat :=
  ([(0, 0x7F), (0x80, 0x7FF), (0x800, 0xD7FF), (0xE000, 0xFFFF), (0x10000, 0x10FFFF)].flatMap fun (first, last) =>
    [first, last] ++ ((List.range 21).flatMap fun i => [first + 2 ^ i, last - 2 ^ i].filter fun c => first ≤ c && c ≤ last)).filter isScalarValue

/-- spec 061 FR15: §3.9.3/prose-1 and §3.9.3/table-1: the bytes of scalar values of every row, bit for bit by the letters of table 3-6. [Unicode Standard: 3.9.3/prose-1, table-1] -/
theorem bits_of_table_3_6 :
    someValues.all (fun c => match table36.find? (c ≤ ·.1) with | some (_, scalar, bytes) => utf8.encodeValue c == fillAll bytes (lettersOf scalar.toList c) | none => false) = true := by
  decide +kernel

/-- spec 061 FR15: §3.9.2/prose-1, §3.9.2/table-1 and §3.9.2/prose-6: the same of table 3-5, where wwww is uuuuu less one. [Unicode Standard: 3.9.2/prose-1, table-1, prose-6] -/
theorem bits_of_table_3_5 :
    someValues.all (fun c =>
      let bits := lettersOf "000uuuuuxxxxxxxxxxxxxxxx".toList c
      let u := (bits.filter (·.1 == 'u')).foldl (fun n (_, b) => 2 * n + b.toNat) 0
      utf16.encodeValue c == if c < 0x10000 then fillAll ["xxxxxxxxxxxxxxxx"] (lettersOf "xxxxxxxxxxxxxxxx".toList c) else fillAll ["110110wwwwxxxxxx", "110111xxxxxxxxxx"] (lettersOf "wwww".toList (u - 1) ++ bits)) = true := by
  decide +kernel

/-- spec 061 FR15: D80 to D83, §3.9/prose-16 to §3.9/prose-19, §3.9/requirement-7 and §3.9/prose-43: the largest unit of each form and the number behind it; a unit of 16 bits among bytes; and a string of bytes that is one, and not in UTF-8. [Unicode Standard: 3.9/prose-16, requirement-7/1, 2, prose-17, prose-18, prose-19, prose-43/1, 2; explains: 3.9/prose-43/3] -/
theorem strings :
    [(utf8, 0xFF), (utf16, 0xFFFF), (utf32, 0xFFFFFFFF)].map (fun (form, n) => (form.isString [n], form.isString [n + 1])) = .replicate 3 (true, false) ∧ utf8.isString [0x4D, 0x430] = false ∧
    (utf8.isString [0xC0, 0x80, 0x61, 0xF3], utf8.isWellFormed [0xC0, 0x80, 0x61, 0xF3], utf8.decode? [0xC0, 0x80, 0x61, 0xF3]) = (true, false, none) := by
  decide +kernel

/-! ## Well-formed and ill-formed -/

/-- Table 3-7, its nine rows: the code points, and the range of each byte. -/
private def table37 : List (Nat × Nat × List (Nat × Nat)) := [(0, 0x7F, [(0, 0x7F)]), (0x80, 0x7FF, [(0xC2, 0xDF), (0x80, 0xBF)]), (0x800, 0xFFF, [(0xE0, 0xE0), (0xA0, 0xBF), (0x80, 0xBF)]), (0x1000, 0xCFFF, [(0xE1, 0xEC), (0x80, 0xBF), (0x80, 0xBF)]),
  (0xD000, 0xD7FF, [(0xED, 0xED), (0x80, 0x9F), (0x80, 0xBF)]), (0xE000, 0xFFFF, [(0xEE, 0xEF), (0x80, 0xBF), (0x80, 0xBF)]), (0x10000, 0x3FFFF, [(0xF0, 0xF0), (0x90, 0xBF), (0x80, 0xBF), (0x80, 0xBF)]),
  (0x40000, 0xFFFFF, [(0xF1, 0xF3), (0x80, 0xBF), (0x80, 0xBF), (0x80, 0xBF)]), (0x100000, 0x10FFFF, [(0xF4, 0xF4), (0x80, 0x8F), (0x80, 0xBF), (0x80, 0xBF)])]

/-- spec 061 FR15: §3.9.3/table-2, table 3-7, §3.9.3/prose-3 and §3.9.3/prose-8: for each row the lowest bytes are the first code point and the highest ones the last, and with one byte below its range, or above it, nothing well-formed begins there. [Unicode Standard: 3.9.3/prose-3, prose-8/1 to 3, table-2; explains: 3.9.3/prose-8/4] -/
theorem utf8_table_3_7 :
    table37.all (fun (low, high, bytes) => utf8.decode? (bytes.map (·.1)) == some [low] && utf8.decode? (bytes.map (·.2)) == some [high]) = true ∧
    table37.all (fun (_, _, bytes) => (List.range bytes.length).all fun i => i == 0 || [(bytes.getD i (0, 0)).1 - 1, (bytes.getD i (0, 0)).2 + 1].all fun wrong => !utf8.isWellFormed ((bytes.map (·.1)).set i wrong)) = true := by
  decide +kernel

/-- Whether some row of table 3-7 begins with a byte. -/
private def isFirstByte (b : Nat) : Bool := table37.any fun (_, _, bytes) => match bytes with | (low, high) :: _ => low ≤ b && b ≤ high | [] => false

/-- spec 061 FR15: §3.9.3/table-2 and §3.9.3/prose-14, of each byte: by the table it is the first one of a sequence or not, and C0, C1 and F5 to FF are in none: whatever stands before them and behind them. [Unicode Standard: 3.9.3/prose-3, table-2, prose-14] -/
theorem bytes_by_table_3_7 :
    (List.range 0x100).all (fun b => (utf8.first b).isSome == isFirstByte b) = true ∧
    ([0xC0, 0xC1] ++ (List.range 11).map (· + 0xF5)).all (fun b => [[b], [b, 0x80], [0xE1, b], [0xE1, b, 0x80], [0xE1, 0x80, b], [0xF1, 0x80, 0x80, b]].all fun units => !utf8.isWellFormed units) = true := by
  decide +kernel

/-- spec 061 FR15: §3.9.3/prose-9 to §3.9.3/prose-11, §3.9.3/prose-5, §3.9/prose-32 to §3.9/prose-34 and §3.9/prose-43: the sequences that the text calls well-formed and those that it calls ill-formed, and the pieces of two of them. [Unicode Standard: 3.9/prose-23, prose-30/2 to 4, prose-31, prose-32/1, 2, prose-33/1 to 3, prose-34/1, 2, requirement-9; 3.9.3/prose-5, prose-9, prose-10, prose-11] -/
theorem sequences_of_utf8 :
    [[0xF4, 0x80, 0x83, 0x92], [0x41, 0xC3, 0xB1, 0x42]].map utf8.isWellFormed = [true, true] ∧
    [[0xC0, 0xAF], [0xE0, 0x9F, 0x80], [0xED, 0xA0, 0x80], [0xED, 0xBF, 0xBF], [0x41, 0xC2, 0xC3, 0xB1, 0x42], [0xC2, 0xC3], [0xC0, 0x80, 0x61, 0xF3]].map utf8.isWellFormed = .replicate 7 false ∧
    utf8.pieces [0x41, 0xC3, 0xB1, 0x42] = [.value 0x41 1, .value 0xF1 2, .value 0x42 1] ∧ utf8.pieces [0x41, 0xC2, 0xC3, 0xB1, 0x42] = [.value 0x41 1, .illFormed 1, .value 0xF1 2, .value 0x42 1] := by
  decide +kernel

/-- spec 061 FR15: §3.9.1/prose-3, §3.9.1/prose-4, §3.9.2/prose-3 and §3.9/prose-42: units of UTF-32 that are surrogates or too large; surrogates of UTF-16 alone and in the wrong order; and two strings that are ill-formed, whose concatenation is not. [Unicode Standard: 3.9/prose-15/1, 2, prose-35, prose-36, prose-42/1, 2, requirement-9; 3.9.1/prose-3, prose-4; 3.9.2/prose-3] -/
theorem sequences_of_the_others :
    [[0xD7FF], [0xD800], [0xDFFF], [0xE000], [0x10FFFF], [0x110000], [0xFFFFFFFF]].map utf32.isWellFormed = [true, false, false, true, true, false, false] ∧
    [[0xD800], [0xDC00], [0xDC00, 0xD800], [0xD800, 0xDC00], [0xD800, 0xD800, 0xDC00], [0x4D, 0xD800], [0xDF02, 0x4D], [0x4D, 0xD800, 0xDF02, 0x4D]].map utf16.isWellFormed = [false, false, false, true, false, false, false, true] := by
  decide +kernel

/-- spec 061 FR15: §3.2.4/requirement-1 to §3.2.4/requirement-3 and §3.2.4/prose-5: of the same units each form makes its own text; nothing ill-formed comes of a text, for one with a surrogate has no units; and what is ill-formed between two letters is no character and isn't left out. [Unicode Standard: 3.2.4/requirement-1, requirement-2, requirement-3, prose-5/1; explains: 3.2.4/prose-5/2] -/
theorem units_are_read_by_their_form :
    (utf8.decode? [0xD0, 0xB0], utf16.decode? [0xD0, 0xB0], utf32.decode? [0xD0, 0xB0]) = (some [0x430], some [0xD0, 0xB0], some [0xD0, 0xB0]) ∧ [utf8, utf16, utf32].map (·.encode? [0xD800, 0xDF02]) = [none, none, none] ∧
    (utf8.decode? [0x61, 0xFF, 0x62], utf8.decode [0x61, 0xFF, 0x62], utf16.decode [0x61, 0xD800, 0x62]) = (none, [0x61, 0xFFFD, 0x62], [0x61, 0xFFFD, 0x62]) := by
  decide +kernel

/-! ## Conversion and replacement (§3.9.4 to §3.9.6) -/

/-- spec 061 FR15: D93, §3.9.4/prose-1 and §3.9.4/requirement-1: from each form to each other one, and none of what is ill-formed. [Unicode Standard: 3.9.4/prose-1, requirement-1/1, 3] -/
theorem conversions :
    (utf8.convert? utf16 [0xF0, 0x90, 0x8C, 0x82], utf16.convert? utf8 [0xD800, 0xDF02], utf32.convert? utf16 [0x10302], utf16.convert? utf32 [0xD800, 0xDF02]) = (some [0xD800, 0xDF02], some [0xF0, 0x90, 0x8C, 0x82], some [0xD800, 0xDF02], some [0x10302]) ∧
    (utf8.convert? utf16 [0x41, 0xC2], utf16.convert? utf8 [0x41, 0xD800], utf32.convert? utf8 [0xD800]) = (none, none, none) := by
  decide +kernel

/-- spec 061 FR15: §3.2.4/requirement-4, §3.9.5/requirement-1, §3.9.5/requirement-2 and §3.9.6/table-1 to §3.9.6/table-4: a byte that begins a sequence and isn't followed by one that goes on; and the four tables, with one U+FFFD for each maximal subpart. [Unicode Standard: 3.2.4/requirement-4/1 to 3; 3.9.5/requirement-1/3, requirement-2/2 to 4, requirement-3/1, 2; 3.9.6/prose-11/1, 2, prose-12/1, 2, table-1, table-2, table-3, table-4; explains: 3.9.5/requirement-2/1] -/
theorem maximal_subparts :
    utf8.decode [0xC2, 0x41, 0x42] = [0xFFFD, 0x41, 0x42] ∧
    utf8.decode [0xC0, 0xAF, 0xE0, 0x80, 0xBF, 0xF0, 0x81, 0x82, 0x41] = .replicate 8 0xFFFD ++ [0x41] ∧ utf8.decode [0xED, 0xA0, 0x80, 0xED, 0xBF, 0xBF, 0xED, 0xAF, 0x41] = .replicate 8 0xFFFD ++ [0x41] ∧
    utf8.decode [0xF4, 0x91, 0x92, 0x93, 0xFF, 0x41, 0x80, 0xBF, 0x42] = .replicate 5 0xFFFD ++ [0x41, 0xFFFD, 0xFFFD, 0x42] ∧
    utf8.decode [0xE1, 0x80, 0xE2, 0xF0, 0x91, 0x92, 0xF1, 0xBF, 0x41] = .replicate 4 0xFFFD ++ [0x41] ∧ utf8.pieces [0xE1, 0x80, 0xE2, 0xF0, 0x91, 0x92, 0xF1, 0xBF, 0x41] = [.illFormed 2, .illFormed 1, .illFormed 3, .illFormed 2, .value 0x41 1] ∧
    (utf16.decode [0x4D, 0xD800, 0x4D, 0xDC00], utf32.decode [0x4D, 0xD800, 0x110000]) = ([0x4D, 0xFFFD, 0x4D, 0xFFFD], [0x4D, 0xFFFD, 0xFFFD]) := by
  decide +kernel

/-! ## Encoding schemes (§3.10) -/

/-- The text of the examples as code units of UTF-16 and of UTF-32. -/
private def units16 : List Nat := [0x4D, 0x430, 0x4E8C, 0xD800, 0xDF02]
private def units32 : List Nat := [0x4D, 0x430, 0x4E8C, 0x10302]

/-- The same as bytes, in both orders. -/
private def big16 : List Nat := [0x00, 0x4D, 0x04, 0x30, 0x4E, 0x8C, 0xD8, 0x00, 0xDF, 0x02]
private def little16 : List Nat := [0x4D, 0x00, 0x30, 0x04, 0x8C, 0x4E, 0x00, 0xD8, 0x02, 0xDF]
private def big32 : List Nat := [0x00, 0x00, 0x00, 0x4D, 0x00, 0x00, 0x04, 0x30, 0x00, 0x00, 0x4E, 0x8C, 0x00, 0x01, 0x03, 0x02]
private def little32 : List Nat := [0x4D, 0x00, 0x00, 0x00, 0x30, 0x04, 0x00, 0x00, 0x8C, 0x4E, 0x00, 0x00, 0x02, 0x03, 0x01, 0x00]

/-- spec 061 FR15: D95 to D98, §3.10/prose-4, §3.10/prose-5, §3.10/prose-8, §3.10/prose-11, §3.10/prose-14 and §3.10/table-1: the units as bytes of each scheme, with a mark and without one, and back. [Unicode Standard: 3.10/prose-4, prose-7, prose-8, prose-10, prose-11, prose-13, prose-14, requirement-2/1, table-1] -/
theorem schemes_of_utf16 :
    (EncodingScheme.utf16be.serialize units16, EncodingScheme.utf16le.serialize units16) = (big16, little16) ∧
    (EncodingScheme.utf16.serialize units16 .bigEndian true, EncodingScheme.utf16.serialize units16 .littleEndian true, EncodingScheme.utf16.serialize units16) = ([0xFE, 0xFF] ++ big16, [0xFF, 0xFE] ++ little16, big16) ∧
    (EncodingScheme.utf16be.parse big16, EncodingScheme.utf16le.parse little16) = ((units16, 0), (units16, 0)) ∧ [[0xFE, 0xFF] ++ big16, [0xFF, 0xFE] ++ little16, big16].map (EncodingScheme.utf16.parse ·) = .replicate 3 (units16, 0) ∧
    (let units := [0x4D, 0xD0, 0xB0, 0xE4, 0xBA, 0x8C, 0xF0, 0x90, 0x8C, 0x82]; EncodingScheme.utf8.serialize units = units ∧ EncodingScheme.utf8.parse units = (units, 0)) := by
  decide +kernel

/-- spec 061 FR15: D99 to D101, §3.10/prose-19, §3.10/prose-22, §3.10/prose-25 and §3.10/table-2: the same of UTF-32. [Unicode Standard: 3.10/prose-18, prose-19, prose-21, prose-22, prose-24, prose-25, requirement-3/1, table-2] -/
theorem schemes_of_utf32 :
    (EncodingScheme.utf32be.serialize units32, EncodingScheme.utf32le.serialize units32) = (big32, little32) ∧
    (EncodingScheme.utf32.serialize units32 .bigEndian true, EncodingScheme.utf32.serialize units32 .littleEndian true, EncodingScheme.utf32.serialize units32) = ([0, 0, 0xFE, 0xFF] ++ big32, [0xFF, 0xFE, 0, 0] ++ little32, big32) ∧
    (EncodingScheme.utf32be.parse big32, EncodingScheme.utf32le.parse little32) = ((units32, 0), (units32, 0)) ∧ [[0, 0, 0xFE, 0xFF] ++ big32, [0xFF, 0xFE, 0, 0] ++ little32, big32].map (EncodingScheme.utf32.parse ·) = .replicate 3 (units32, 0) := by
  decide +kernel

/-- spec 061 FR15: §3.10/prose-9, §3.10/prose-12, §3.10/prose-15, §3.10/prose-20, §3.10/prose-23, §3.10/prose-26, §3.10/requirement-2 and §3.10/requirement-3: where the name of a scheme has an order, U+FEFF at the beginning is a part of the text; without one it says the order and is none; and where there is none, a protocol can say little-endian. [Unicode Standard: 3.2.5/requirement-1; 3.10/prose-9, prose-12, prose-15/1, 2, requirement-2/2, prose-20, prose-23, prose-26/1, 2, requirement-3/2] -/
theorem byte_order_marks :
    (EncodingScheme.utf16be.parse [0xFE, 0xFF, 0x00, 0x4D], EncodingScheme.utf16le.parse [0xFF, 0xFE, 0x4D, 0x00]) = (([0xFEFF, 0x4D], 0), ([0xFEFF, 0x4D], 0)) ∧
    (EncodingScheme.utf32be.parse [0, 0, 0xFE, 0xFF], EncodingScheme.utf32le.parse [0xFF, 0xFE, 0, 0]) = (([0xFEFF], 0), ([0xFEFF], 0)) ∧
    (EncodingScheme.utf16.parse [0xFF, 0xFE, 0x4D, 0x00], EncodingScheme.utf16.parse [0x4D, 0x00], EncodingScheme.utf16.parse [0x4D, 0x00] .littleEndian) = (([0x4D], 0), ([0x4D00], 0), ([0x4D], 0)) ∧
    (EncodingScheme.utf32.parse [0xFF, 0xFE, 0, 0, 0x4D, 0, 0, 0], EncodingScheme.utf32.parse [0, 0, 0, 0x4D], EncodingScheme.utf32.parse [0x4D, 0, 0, 0] .littleEndian) = (([0x4D], 0), ([0x4D], 0), ([0x4D], 0)) ∧
    -- Only the first one is a mark.
    EncodingScheme.utf16.parse [0xFE, 0xFF, 0xFE, 0xFF, 0x00, 0x4D] = ([0xFEFF, 0x4D], 0) := by
  decide +kernel

/-- spec 061 FR15: C11, §3.2.5/requirement-1: bytes that are less than a unit at the end, and a surrogate alone, are ill-formed. -/
theorem bytes_that_are_left :
    EncodingScheme.utf16.parse [0x00, 0x4D, 0x04] = ([0x4D], 1) ∧ EncodingScheme.utf16.decode [0x00, 0x4D, 0x04] = [0x4D, 0xFFFD] ∧ EncodingScheme.utf16be.decode [0xD8, 0x00, 0x00, 0x4D] = [0xFFFD, 0x4D] ∧ EncodingScheme.utf32be.decode [0, 0, 0, 0x4D, 0, 1] = [0x4D, 0xFFFD] := by
  decide +kernel

end Unicode.EncodingTest
