# The Unicode Standard, chapter 3

49 statements, each written from its sentence, definition or table before any program ran on it, as they were then. `Unicode/Encoding/FormsTest.lean` and `Unicode/ConformanceTest.lean` have them as they are now.

13 on encoding forms and schemes (§3.8 to §3.10), written with their Lean on Jan 1 2027, 22:13 by the clock of this machine, and 4 more at 22:49. The first run held all 17.
26 on the other sections, 22:21. The first run held 24. 2 did not hold as they were written:
- `blocks`: its sets had bits beyond the last code point, where the one side of the comparison is cut off and the other is not;
- `arithmetic_of_syllables`: Lean could not compare tuples of that length, so nothing was said of the syllables.
6 more, 22:49. The first run held all 6.

```text
/-- spec 061 FR15: D71 to D76, §3.8/prose-1 to §3.8/prose-4, §3.8/prose-7, §3.9/prose-2 and §3.9/prose-3: the ends of each range and what stands next to them, and the two units of a pair in both orders. -/
theorem surrogates :
    [0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000].map (fun c => (isHighSurrogate c, isLowSurrogate c, isScalarValue c)) = [(false, false, true), (true, false, false), (true, false, false), (false, true, false), (false, true, false), (false, false, true)] ∧
    [0, 0x10FFFF, 0x110000].map isScalarValue = [true, true, false] ∧ [(0xD800, 0xDF02), (0xDF02, 0xD800), (0xD800, 0xD800), (0x4D, 0xDF02)].map (fun (a, b) => isSurrogatePair a b) = [true, false, false, false] := by
  decide +kernel

/-- Table 3-4, its four code points with their sequences in UTF-32, UTF-16 and UTF-8. -/
private def table34 : List (Nat × List Nat × List Nat × List Nat) := [(0x4D, [0x4D], [0x4D], [0x4D]), (0x430, [0x430], [0x430], [0xD0, 0xB0]), (0x4E8C, [0x4E8C], [0x4E8C], [0xE4, 0xBA, 0x8C]), (0x10302, [0x10302], [0xD800, 0xDF02], [0xF0, 0x90, 0x8C, 0x82])]

/-- spec 061 FR15: D79, §3.9/table-1, §3.9.1/prose-2, §3.9.2/prose-2 and §3.9.3/prose-2: each row of the table in both directions, and its four code points as one text. -/
theorem examples_of_table_3_4 :
    table34.all (fun (c, u32, u16, u8) => [(utf32, u32), (utf16, u16), (utf8, u8)].all fun (form, units) => form.encodeValue c == units && form.decode? units == some [c]) = true ∧
    [(utf32, [0x4D, 0x430, 0x4E8C, 0x10302]), (utf16, [0x4D, 0x430, 0x4E8C, 0xD800, 0xDF02]), (utf8, [0x4D, 0xD0, 0xB0, 0xE4, 0xBA, 0x8C, 0xF0, 0x90, 0x8C, 0x82])].all (fun (form, units) =>
      form.encode? [0x4D, 0x430, 0x4E8C, 0x10302] == some units && form.decode? units == some [0x4D, 0x430, 0x4E8C, 0x10302] && form.isWellFormed units) = true := by
  decide +kernel

/-- spec 061 FR15: §3.9/requirement-5, D91, D92 and tables 3-5 and 3-6, at the ends of each of their rows: how many units there are, a noncharacter and a code point without a character, which have a sequence, and a surrogate, which has none. -/
theorem ends_of_the_rows :
    [0, 0x7F, 0x80, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF].map utf8.encodeValue =
      [[0], [0x7F], [0xC2, 0x80], [0xDF, 0xBF], [0xE0, 0xA0, 0x80], [0xEF, 0xBF, 0xBF], [0xF0, 0x90, 0x80, 0x80], [0xF4, 0x8F, 0xBF, 0xBF]] ∧
    [0xFFFF, 0x10000, 0x103FF, 0x10400, 0x10FFFF].map utf16.encodeValue = [[0xFFFF], [0xD800, 0xDC00], [0xD800, 0xDFFF], [0xD801, 0xDC00], [0xDBFF, 0xDFFF]] ∧
    [utf8, utf16, utf32].all (fun form => (form.encode? [0xFFFE, 0x378]).isSome && form.encode? [0x41, 0xD800] == none) = true := by
  decide +kernel

/-- Table 3-7, its nine rows: the code points, and the range of each byte. -/
private def table37 : List (Nat × Nat × List (Nat × Nat)) := [(0, 0x7F, [(0, 0x7F)]), (0x80, 0x7FF, [(0xC2, 0xDF), (0x80, 0xBF)]), (0x800, 0xFFF, [(0xE0, 0xE0), (0xA0, 0xBF), (0x80, 0xBF)]), (0x1000, 0xCFFF, [(0xE1, 0xEC), (0x80, 0xBF), (0x80, 0xBF)]),
  (0xD000, 0xD7FF, [(0xED, 0xED), (0x80, 0x9F), (0x80, 0xBF)]), (0xE000, 0xFFFF, [(0xEE, 0xEF), (0x80, 0xBF), (0x80, 0xBF)]), (0x10000, 0x3FFFF, [(0xF0, 0xF0), (0x90, 0xBF), (0x80, 0xBF), (0x80, 0xBF)]),
  (0x40000, 0xFFFFF, [(0xF1, 0xF3), (0x80, 0xBF), (0x80, 0xBF), (0x80, 0xBF)]), (0x100000, 0x10FFFF, [(0xF4, 0xF4), (0x80, 0x8F), (0x80, 0xBF), (0x80, 0xBF)])]

/-- spec 061 FR15: §3.9.3/table-2, table 3-7, §3.9.3/prose-3 and §3.9.3/prose-8: for each row the lowest bytes are the first code point and the highest ones the last, and with one byte below its range, or above it, nothing well-formed begins there. -/
theorem utf8_table_3_7 :
    table37.all (fun (low, high, bytes) => utf8.decode? (bytes.map (·.1)) == some [low] && utf8.decode? (bytes.map (·.2)) == some [high]) = true ∧
    table37.all (fun (_, _, bytes) => (List.range bytes.length).all fun i => i == 0 || [(bytes.getD i (0, 0)).1 - 1, (bytes.getD i (0, 0)).2 + 1].all fun wrong => !utf8.isWellFormed ((bytes.map (·.1)).set i wrong)) = true := by
  decide +kernel

/-- Whether some row of table 3-7 begins with a byte. -/
private def isFirstByte (b : Nat) : Bool := table37.any fun (_, _, bytes) => match bytes with | (low, high) :: _ => low ≤ b && b ≤ high | [] => false

/-- spec 061 FR15: §3.9.3/table-2 and §3.9.3/prose-14, of each byte: by the table it is the first one of a sequence or not, and C0, C1 and F5 to FF are in none: whatever stands before them and behind them. -/
theorem bytes_by_table_3_7 :
    (List.range 0x100).all (fun b => (utf8.first b).isSome == isFirstByte b) = true ∧
    ([0xC0, 0xC1] ++ (List.range 11).map (· + 0xF5)).all (fun b => [[b], [b, 0x80], [0xE1, b], [0xE1, b, 0x80], [0xE1, 0x80, b], [0xF1, 0x80, 0x80, b]].all fun units => !utf8.isWellFormed units) = true := by
  decide +kernel

/-- spec 061 FR15: §3.9.3/prose-9 to §3.9.3/prose-11, §3.9.3/prose-5, §3.9/prose-32 to §3.9/prose-34 and §3.9/prose-43: the sequences that the text calls well-formed and those that it calls ill-formed, and the pieces of two of them. -/
theorem sequences_of_utf8 :
    [[0xF4, 0x80, 0x83, 0x92], [0x41, 0xC3, 0xB1, 0x42]].map utf8.isWellFormed = [true, true] ∧
    [[0xC0, 0xAF], [0xE0, 0x9F, 0x80], [0xED, 0xA0, 0x80], [0xED, 0xBF, 0xBF], [0x41, 0xC2, 0xC3, 0xB1, 0x42], [0xC2, 0xC3], [0xC0, 0x80, 0x61, 0xF3]].map utf8.isWellFormed = .replicate 7 false ∧
    utf8.pieces [0x41, 0xC3, 0xB1, 0x42] = [.value 0x41 1, .value 0xF1 2, .value 0x42 1] ∧ utf8.pieces [0x41, 0xC2, 0xC3, 0xB1, 0x42] = [.value 0x41 1, .illFormed 1, .value 0xF1 2, .value 0x42 1] := by
  decide +kernel

/-- spec 061 FR15: §3.9.1/prose-3, §3.9.1/prose-4, §3.9.2/prose-3 and §3.9/prose-42: units of UTF-32 that are surrogates or too large; surrogates of UTF-16 alone and in the wrong order; and two strings that are ill-formed, whose concatenation is not. -/
theorem sequences_of_the_others :
    [[0xD7FF], [0xD800], [0xDFFF], [0xE000], [0x10FFFF], [0x110000], [0xFFFFFFFF]].map utf32.isWellFormed = [true, false, false, true, true, false, false] ∧
    [[0xD800], [0xDC00], [0xDC00, 0xD800], [0xD800, 0xDC00], [0xD800, 0xD800, 0xDC00], [0x4D, 0xD800], [0xDF02, 0x4D], [0x4D, 0xD800, 0xDF02, 0x4D]].map utf16.isWellFormed = [false, false, false, true, false, false, false, true] := by
  decide +kernel

/-- spec 061 FR15: D93, §3.9.4/prose-1 and §3.9.4/requirement-1: from each form to each other one, and none of what is ill-formed. -/
theorem conversions :
    (utf8.convert? utf16 [0xF0, 0x90, 0x8C, 0x82], utf16.convert? utf8 [0xD800, 0xDF02], utf32.convert? utf16 [0x10302], utf16.convert? utf32 [0xD800, 0xDF02]) = (some [0xD800, 0xDF02], some [0xF0, 0x90, 0x8C, 0x82], some [0xD800, 0xDF02], some [0x10302]) ∧
    (utf8.convert? utf16 [0x41, 0xC2], utf16.convert? utf8 [0x41, 0xD800], utf32.convert? utf8 [0xD800]) = (none, none, none) := by
  decide +kernel

/-- spec 061 FR15: §3.2.4/requirement-4, §3.9.5/requirement-1, §3.9.5/requirement-2 and §3.9.6/table-1 to §3.9.6/table-4: a byte that begins a sequence and isn't followed by one that goes on; and the four tables, with one U+FFFD for each maximal subpart. -/
theorem maximal_subparts :
    utf8.decode [0xC2, 0x41, 0x42] = [0xFFFD, 0x41, 0x42] ∧
    utf8.decode [0xC0, 0xAF, 0xE0, 0x80, 0xBF, 0xF0, 0x81, 0x82, 0x41] = .replicate 8 0xFFFD ++ [0x41] ∧ utf8.decode [0xED, 0xA0, 0x80, 0xED, 0xBF, 0xBF, 0xED, 0xAF, 0x41] = .replicate 8 0xFFFD ++ [0x41] ∧
    utf8.decode [0xF4, 0x91, 0x92, 0x93, 0xFF, 0x41, 0x80, 0xBF, 0x42] = .replicate 5 0xFFFD ++ [0x41, 0xFFFD, 0xFFFD, 0x42] ∧
    utf8.decode [0xE1, 0x80, 0xE2, 0xF0, 0x91, 0x92, 0xF1, 0xBF, 0x41] = .replicate 4 0xFFFD ++ [0x41] ∧ utf8.pieces [0xE1, 0x80, 0xE2, 0xF0, 0x91, 0x92, 0xF1, 0xBF, 0x41] = [.illFormed 2, .illFormed 1, .illFormed 3, .illFormed 2, .value 0x41 1] ∧
    (utf16.decode [0x4D, 0xD800, 0x4D, 0xDC00], utf32.decode [0x4D, 0xD800, 0x110000]) = ([0x4D, 0xFFFD, 0x4D, 0xFFFD], [0x4D, 0xFFFD, 0xFFFD]) := by
  decide +kernel

/-- The text of the examples as code units of UTF-16 and of UTF-32. -/
private def units16 : List Nat := [0x4D, 0x430, 0x4E8C, 0xD800, 0xDF02]

private def units32 : List Nat := [0x4D, 0x430, 0x4E8C, 0x10302]

/-- The same as bytes, in both orders. -/
private def big16 : List Nat := [0x00, 0x4D, 0x04, 0x30, 0x4E, 0x8C, 0xD8, 0x00, 0xDF, 0x02]

private def little16 : List Nat := [0x4D, 0x00, 0x30, 0x04, 0x8C, 0x4E, 0x00, 0xD8, 0x02, 0xDF]

private def big32 : List Nat := [0x00, 0x00, 0x00, 0x4D, 0x00, 0x00, 0x04, 0x30, 0x00, 0x00, 0x4E, 0x8C, 0x00, 0x01, 0x03, 0x02]

private def little32 : List Nat := [0x4D, 0x00, 0x00, 0x00, 0x30, 0x04, 0x00, 0x00, 0x8C, 0x4E, 0x00, 0x00, 0x02, 0x03, 0x01, 0x00]

/-- spec 061 FR15: D95 to D98, §3.10/prose-4, §3.10/prose-5, §3.10/prose-8, §3.10/prose-11, §3.10/prose-14 and §3.10/table-1: the units as bytes of each scheme, with a mark and without one, and back. -/
theorem schemes_of_utf16 :
    (EncodingScheme.utf16be.serialize units16, EncodingScheme.utf16le.serialize units16) = (big16, little16) ∧
    (EncodingScheme.utf16.serialize units16 .bigEndian true, EncodingScheme.utf16.serialize units16 .littleEndian true, EncodingScheme.utf16.serialize units16) = ([0xFE, 0xFF] ++ big16, [0xFF, 0xFE] ++ little16, big16) ∧
    (EncodingScheme.utf16be.parse big16, EncodingScheme.utf16le.parse little16) = ((units16, 0), (units16, 0)) ∧ [[0xFE, 0xFF] ++ big16, [0xFF, 0xFE] ++ little16, big16].map (EncodingScheme.utf16.parse ·) = .replicate 3 (units16, 0) ∧
    (let units := [0x4D, 0xD0, 0xB0, 0xE4, 0xBA, 0x8C, 0xF0, 0x90, 0x8C, 0x82]; EncodingScheme.utf8.serialize units = units ∧ EncodingScheme.utf8.parse units = (units, 0)) := by
  decide +kernel

/-- spec 061 FR15: D99 to D101, §3.10/prose-19, §3.10/prose-22, §3.10/prose-25 and §3.10/table-2: the same of UTF-32. -/
theorem schemes_of_utf32 :
    (EncodingScheme.utf32be.serialize units32, EncodingScheme.utf32le.serialize units32) = (big32, little32) ∧
    (EncodingScheme.utf32.serialize units32 .bigEndian true, EncodingScheme.utf32.serialize units32 .littleEndian true, EncodingScheme.utf32.serialize units32) = ([0, 0, 0xFE, 0xFF] ++ big32, [0xFF, 0xFE, 0, 0] ++ little32, big32) ∧
    (EncodingScheme.utf32be.parse big32, EncodingScheme.utf32le.parse little32) = ((units32, 0), (units32, 0)) ∧ [[0, 0, 0xFE, 0xFF] ++ big32, [0xFF, 0xFE, 0, 0] ++ little32, big32].map (EncodingScheme.utf32.parse ·) = .replicate 3 (units32, 0) := by
  decide +kernel

/-- spec 061 FR15: §3.10/prose-9, §3.10/prose-12, §3.10/prose-15, §3.10/prose-20, §3.10/prose-23, §3.10/prose-26, §3.10/requirement-2 and §3.10/requirement-3: where the name of a scheme has an order, U+FEFF at the beginning is a part of the text; without one it says the order and is none; and where there is none, a protocol can say little-endian. -/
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

/-- Every 1,091st number and those at the ends of the rows, without the surrogates. -/
private def someValues : List Nat := ((List.range 1024).map (1091 * ·) ++ [0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF]).filter isScalarValue

/-- spec 061 FR15: §3.9.3/prose-1 and §3.9.3/table-1: the bytes of a thousand scalar values, bit for bit by the letters of table 3-6. -/
theorem bits_of_table_3_6 :
    someValues.all (fun c => match table36.find? (c ≤ ·.1) with | some (_, scalar, bytes) => utf8.encodeValue c == fillAll bytes (lettersOf scalar.toList c) | none => false) = true := by
  decide +kernel

/-- spec 061 FR15: §3.9.2/prose-1, §3.9.2/table-1 and §3.9.2/prose-6: the same of table 3-5, where wwww is uuuuu less one. -/
theorem bits_of_table_3_5 :
    someValues.all (fun c =>
      let bits := lettersOf "000uuuuuxxxxxxxxxxxxxxxx".toList c
      let u := (bits.filter (·.1 == 'u')).foldl (fun n (_, b) => 2 * n + b.toNat) 0
      utf16.encodeValue c == if c < 0x10000 then fillAll ["xxxxxxxxxxxxxxxx"] (lettersOf "xxxxxxxxxxxxxxxx".toList c) else fillAll ["110110wwwwxxxxxx", "110111xxxxxxxxxx"] (lettersOf "wwww".toList (u - 1) ++ bits)) = true := by
  decide +kernel

/-- spec 061 FR15: D80 to D83, §3.9/prose-16 to §3.9/prose-19, §3.9/requirement-7 and §3.9/prose-43: the largest unit of each form and the number behind it; a unit of 16 bits among bytes; and a string of bytes that is one, and not in UTF-8. -/
theorem strings :
    [(utf8, 0xFF), (utf16, 0xFFFF), (utf32, 0xFFFFFFFF)].map (fun (form, n) => (form.isString [n], form.isString [n + 1])) = .replicate 3 (true, false) ∧ utf8.isString [0x4D, 0x430] = false ∧
    (utf8.isString [0xC0, 0x80, 0x61, 0xF3], utf8.isWellFormed [0xC0, 0x80, 0x61, 0xF3], utf8.decode? [0xC0, 0x80, 0x61, 0xF3]) = (true, false, none) := by
  decide +kernel

/-- spec 061 FR15: §3.2.4/requirement-1 to §3.2.4/requirement-3 and §3.2.4/prose-5: of the same units each form makes its own text; nothing ill-formed comes of a text, for one with a surrogate has no units; and what is ill-formed between two letters is no character and isn't left out. -/
theorem units_are_read_by_their_form :
    (utf8.decode? [0xD0, 0xB0], utf16.decode? [0xD0, 0xB0], utf32.decode? [0xD0, 0xB0]) = (some [0x430], some [0xD0, 0xB0], some [0xD0, 0xB0]) ∧ [utf8, utf16, utf32].map (·.encode? [0xD800, 0xDF02]) = [none, none, none] ∧
    (utf8.decode? [0x61, 0xFF, 0x62], utf8.decode [0x61, 0xFF, 0x62], utf16.decode [0x61, 0xD800, 0x62]) = (none, [0x61, 0xFFFD, 0x62], [0x61, 0xFFFD, 0x62]) := by
  decide +kernel

/-- The code points with a type by D10a. -/
private def withType (type : CodePointType) (from' count : Nat) : Bool := (List.range count).all fun i => reference.codePointType (from' + i) == type

/-- spec 061 FR1: D10a, D14, D15, D49, D71 and D73, §3.4/prose-10, §3.4/prose-41, §3.4/prose-44 and §3.5.10/prose-1: one code point of each of the seven classes, in their order, and the ends of those that are ranges, of every code point. -/
theorem types_of_code_points :
    [0x41, 0xAD, 0x9, 0xE000, 0xD800, 0xFFFE, 0x378].map reference.codePointType = [.graphic, .format, .control, .privateUse, .surrogate, .noncharacter, .reserved] ∧
    havingCategory [.Co] = ranges [(0xE000, 0xF8FF), (0xF0000, 0xFFFFD), (0x100000, 0x10FFFD)] ∧ havingCategory [.Cs] = range 0xD800 0xDFFF ∧
    havingOne Gen.isNoncharacterCodePointOfClass = Nat.lor (range 0xFDD0 0xFDEF) (ranges ((List.range 17).map fun n => (0x10000 * n + 0xFFFE, 0x10000 * n + 0xFFFF))) ∧
    -- A noncharacter is never assigned to a character, and is not reserved for one.
    less (havingOne Gen.isNoncharacterCodePointOfClass) free = 0 := by
  decide +kernel

/-- spec 061 FR1: C1, C2 and C3, §3.2.1/requirement-1, §3.2.1/requirement-2, §3.2.1/requirement-4, §3.2.1/requirement-5, and §3.1/requirement-2: a surrogate, a noncharacter and a code point that isn't assigned are none of the kinds of characters; but each has a value of every property: the default one. -/
theorem no_characters :
    [0xD800, 0xDFFF, 0xFFFE, 0xFDD0, 0x378].map (fun c => (reference.isGraphic c, reference.isBase c, reference.isCombining c, reference.isVariationBase c, reference.isGraphemeBase c)) = .replicate 5 (false, false, false, false, false) ∧
    [0xD800, 0xFFFE, 0x378].map (fun c => (reference.canonicalCombiningClass c, reference.decompositionMapping c, reference.script c, reference.uppercaseMapping c)) = [(0, [0xD800], .Unknown, [0xD800]), (0, [0xFFFE], .Unknown, [0xFFFE]), (0, [0x378], .Unknown, [0x378])] := by
  decide +kernel

/-- spec 061 FR2, FR8: C7 and §3.2.3/requirement-2, its second sentence: what changes nothing of the interpretation doesn't take a noncharacter, a surrogate, a code point without a character or one for private use out of a text, or put U+FFFD in its place: no form and no case does. -/
theorem nothing_is_taken_out :
    (let text := [0x41, 0xFFFE, 0xD800, 0x378, 0xE000]
     [Form.nfc, .nfd, .nfkc, .nfkd].map (reference.normalize · text) = .replicate 4 text ∧ reference.toLowercase text = 0x61 :: text.tail ∧ reference.toUppercase text = text ∧ reference.toCasefold text = 0x61 :: text.tail) := by
  decide +kernel

/-- spec 061 FR2: C6 and C7, §3.2.2/requirement-4, §3.2.2/requirement-6 and §3.2.3/requirement-1: a letter with a ring, the letter and the ring, and U+212B are one text: each form of NFC and NFD gives the same of them, and they aren't the same as the letter alone. -/
theorem equivalent_sequences :
    (let all := [[0xC5], [0x41, 0x30A], [0x212B]]
     all.all (fun a => all.all fun b => reference.areEquivalent false a b && [Form.nfc, .nfd, .nfkc, .nfkd].all fun f => reference.normalize f a == reference.normalize f b) = true) ∧ reference.areEquivalent false [0xC5] [0x41] = false ∧ reference.areEquivalent false [0x41] [0x391] = false := by
  decide +kernel

/-- Whether a list of values of Block is that of ranges which are whole: each from a multiple of 16 on to one before such. `last` is the value before the first one, and `seen` what has been there before it. -/
private def areRanges (blockAt : Nat → Block) (columns : Nat) : Bool :=
  (List.range columns).all fun i => (List.range 16).all fun j => blockAt (16 * i + j) == blockAt (16 * i)

/-- spec 061 FR1: D10b, §3.4/prose-16 to §3.4/prose-24, §3.4/prose-27 and §3.4/prose-29: each code point has one block; in the first two planes the sixteen code points of a column are in the same one, but for the noncharacters at the end of the second plane; a code point in none has No_Block; and the ends of the first two blocks. -/
theorem blocks :
    areRanges reference.block 0x1FFF = true ∧ [0, 0x7F, 0x80, 0xFF, 0x100].map reference.block = [.Basic_Latin, .Basic_Latin, .Latin_1_Supplement, .Latin_1_Supplement, .Latin_Extended_A] ∧
    [0x1FFFE, 0x1FFFF, 0x2FE0, 0x1DF80].map reference.block = [.No_Block, .No_Block, .No_Block, .No_Block] ∧ (Named.names Block.Basic_Latin).contains "Basic_Latin" = true := by
  decide +kernel

/-- spec 061 FR1: §3.4/prose-22 and §3.4/prose-23: every character is in some block, and of the noncharacters those at the end of the planes 1 to 14 are in none. -/
theorem code_points_without_a_block :
    (let none' := having Gen.blockOfClass fun n => Block.ofNat n == .No_Block
     less none' free = 0 ∧ Nat.land none' (havingOne Gen.isNoncharacterCodePointOfClass) = ranges ((List.range 14).map fun n => (0x10000 * n + 0x1FFFE, 0x10000 * n + 0x1FFFF))) := by
  decide +kernel

/-- spec 061 FR1, FR12: §3.4/prose-25, §3.4/prose-26 and §3.4/prose-28: the name of a block is found in capitals, with an underscore or a space, and it is another one than that of any other block, also when only what loose matching looks at counts. -/
theorem names_of_blocks :
    ["BASIC LATIN", "Basic_Latin", "basic-latin", "Basic Latin"].map (Named.ofLooseName? Block) = .replicate 4 (some .Basic_Latin) ∧
    (let all := (Named.all (α := Block)).flatMap fun (_, names) => (names.map looseName).eraseDups; all.eraseDups.length == all.length) = true := by
  decide +kernel

/-- spec 061 FR1: D13, §3.4/prose-38 and §3.4/prose-40: characters whose use is discouraged have the property; a letter next to one hasn't. -/
theorem deprecated_characters : [0x149, 0x673, 0x17A3, 0x206A, 0x2329, 0xE0001, 0x14A, 0x41].map reference.isDeprecated = [true, true, true, true, true, true, false, false] := by decide +kernel

/-- spec 061 FR1: D19 to D31, D46 to D48, §3.5.1 to §3.5.5, §3.5.8 and §3.5.9: a property by its name, with its value for a character and for a code point that has none: an enumerated one, a Boolean one, a number, a mapping to text, and a set. -/
theorem properties_and_values :
    (let value (name : String) (c : Nat) : Option PropertyValue := (property? name).map (·.value reference c)
     [0x41, 0x378].map (value "General_Category") = [some (.named GeneralCategory.Lu.ctorIdx), some (.named GeneralCategory.Cn.ctorIdx)] ∧ [0x41, 0x378].map (value "Uppercase") = [some (.binary true), some (.binary false)] ∧
      [0x35, 0x378].map (value "Numeric_Value") = [some (.number (some 5)), some (.number none)] ∧ [0xDF, 0x378].map (value "Uppercase_Mapping") = [some (.points (some [0x53, 0x53])), some (.points (some [0x378]))] ∧
      [0x41, 0x378].map (value "Script_Extensions") = [some (.set [Script.Latin.ctorIdx]), some (.set [Script.Unknown.ctorIdx])]) ∧
    ((property? "gc").map (·.names), (property? "General_Category").map (·.names)) = (some ["gc", "General_Category"], some ["gc", "General_Category"]) ∧ (Named.names GeneralCategory.Sc, Named.ofName? GeneralCategory "Currency_Symbol") = (["Sc", "Currency_Symbol"], some .Sc) := by
  decide +kernel

/-- spec 061 FR1: D26, §3.5.3/prose-1, §3.5.3/prose-4, §3.5.3/prose-5, §3.5.3/requirement-1, §3.5.3/requirement-2 and §3.5.3/requirement-6: a default that isn't the same everywhere, in a Hebrew block, an Arabic one and elsewhere; one that is, for lines; that of a mapping; and the one of Script_Extensions, which is the value of Script, of every code point that no line
lists. -/
theorem default_values :
    [0x5FF, 0x74B, 0x378].map reference.bidiClass = [.R, .AL, .L] ∧ reference.lineBreak 0x378 = .XX ∧ reference.lowercaseMapping 0x378 = [0x378] ∧
    ((List.range 8192).all fun k => match Class.scriptExtensions k with | [one] => one == Class.script k || Class.script k == .Common || Class.script k == .Inherited | _ => true) = true ∧ [0x378, 0x41, 0x1CF5].map reference.scriptExtensions = [[.Unknown], [.Latin], [.Bengali]] := by
  decide +kernel

/-- spec 061 FR2: D50 to D55 by General_Category, §3.6.1/prose-1 to §3.6.1/prose-7, §3.6.1/prose-12, §3.6.1/prose-13, §3.6.1/prose-15, §3.6.1/prose-19 to §3.6.1/prose-23 and §3.6.1/requirement-1: a code point of each of the thirty categories, in the order of UAX #44's table: which of them are graphic, a base, and marks of which kind. -/
theorem kinds_by_category :
    (let all := [0x41, 0x61, 0x1C5, 0x2B0, 0xAA, 0x300, 0x903, 0x488, 0x30, 0x2160, 0xB2, 0x5F, 0x2D, 0x28, 0x29, 0xAB, 0xBB, 0x21, 0x2B, 0x24, 0x5E, 0xA6, 0x20, 0x2028, 0x2029, 0x0, 0xAD, 0xD800, 0xE000, 0x378]
     all.map reference.generalCategory = [.Lu, .Ll, .Lt, .Lm, .Lo, .Mn, .Mc, .Me, .Nd, .Nl, .No, .Pc, .Pd, .Ps, .Pe, .Pi, .Pf, .Po, .Sm, .Sc, .Sk, .So, .Zs, .Zl, .Zp, .Cc, .Cf, .Cs, .Co, .Cn] ∧
      all.map (reference.isGraphic ·) = .replicate 23 true ++ .replicate 5 false ++ [true, false] ∧ all.map (reference.isBase ·) = .replicate 5 true ++ .replicate 3 false ++ .replicate 15 true ++ .replicate 5 false ++ [true, false] ∧
      (all.filter reference.isCombining, all.filter reference.isNonspacing, all.filter reference.isEnclosing, all.filter reference.isSpacing) = ([0x300, 0x903, 0x488], [0x300, 0x488], [0x488], [0x903])) := by
  decide +kernel

/-- spec 061 FR2: §3.6.1/prose-14, §3.11.2/requirement-1, §3.11.4/prose-2, §3.11.4/prose-4 and §3.11.4/table-1, of every code point: only marks have a class above 0; some of these take room, and none encloses; some marks of each kind have 0, and so have all that are no marks; and a character of each row of the table. -/
theorem starters_and_marks :
    (let above := having Gen.canonicalCombiningClassOfClass (!Nat.beq · 0)
     less above (havingCategory [.Mn, .Mc]) = 0 ∧ Nat.land above (havingCategory [.Mc]) ≠ 0 ∧ less (havingCategory [.Mn]) above ≠ 0 ∧ less (havingCategory [.Mc]) above ≠ 0 ∧ Nat.land above (havingCategory [.Me]) = 0) ∧
    [0x34F, 0x300, 0x903, 0x302E, 0x488].map (fun c => (reference.generalCategory c, reference.isStarter c)) = [(.Mn, true), (.Mn, false), (.Mc, true), (.Mc, false), (.Me, true)] ∧ [0xFFFE, 0x378, 0x9, 0xAD, 0xE000].map reference.isStarter = .replicate 5 true := by
  decide +kernel

/-- spec 061 FR2: D51a, D56a, D58 and D59, §3.6.1/prose-9, §3.6.1/prose-28, §3.6.3/prose-1, §3.6.3/prose-4, §3.6.4/prose-41 and §3.6.4/prose-42: a syllable of two jamo is an extended base and a grapheme base, and a tone mark behind it applies to all of it; for D56 the mark has the vowel alone; a mark is a grapheme extender and no base. -/
theorem syllables_as_bases :
    (reference.baseAtStart true [0x1100, 0x1161, 0x302F], reference.baseAtStart false [0x1100, 0x1161, 0x302F], reference.baseAtStart true [0x61, 0x302F], reference.baseAtStart true [0x302F]) = (2, 1, 1, 0) ∧
    (reference.combiningSequences [0x1100, 0x1161, 0x302F] (isExtended := true), reference.combiningSequences [0x1100, 0x1161, 0x302F]) = ([⟨0, 2, 1⟩], [⟨1, 1, 1⟩]) ∧
    [[0x1100, 0x1161], [0x61], [0x300], [0x61, 0x62]].map reference.isGraphemeBaseSequence = [true, true, false, false] ∧ [0x300, 0x61].map reference.isGraphemeExtender = [true, false] := by
  decide +kernel

/-- spec 061 FR2: D61a and P1, §3.6.1/prose-17, §3.6.1/requirement-2, §3.6.4/prose-3, §3.6.4/prose-4, §3.6.4/prose-12 and §3.6.4/requirement-2: a mark depends on the base before it, also over another mark and a joiner; not on one behind it, and not over a letter joiner that is no mark, a tab or a word joiner. -/
theorem bases_of_marks :
    ([0x61, 0x200D, 0x300, 0x301, 0x62].zipIdx.map fun (_, i) => reference.baseOf? [0x61, 0x200D, 0x300, 0x301, 0x62] i) = [none, none, some 0, some 0, none] ∧
    [[0x300, 0x61], [0x9, 0x300], [0x61, 0x200F, 0x300], [0x61, 0x2060, 0x300], [0x61, 0x200C, 0x300]].map (fun t => reference.baseOf? t (if t.length = 2 && t.head? = some 0x300 then 0 else t.length - 1)) = [none, none, none, none, some 0] := by
  decide +kernel

/-- spec 061 FR2: P5, §3.6.4/prose-30, §3.6.4/requirement-7 and §3.6.4/requirement-8: a mark above and one below can be exchanged, and with U+034F between them they can't. -/
theorem marks_in_another_order :
    reference.areEquivalent false [0x61, 0x308, 0x323] [0x61, 0x323, 0x308] = true ∧ reference.areEquivalent false [0x61, 0x308, 0x34F, 0x323] [0x61, 0x323, 0x34F, 0x308] = false ∧ reference.normalize .nfd [0x61, 0x308, 0x34F, 0x323] = [0x61, 0x308, 0x34F, 0x323] := by
  decide +kernel

/-- spec 061 FR2: D57a to D57f, §3.6.2/prose-1, §3.6.2/prose-3 to §3.6.2/prose-8, §3.6.2/prose-12, §3.6.2/prose-15 to §3.6.2/prose-17, §3.6.2/requirement-1, §3.6.2/requirement-3 and §3.6.2/requirement-7: each of the four conditions of a variation base with a character that misses only it; two sequences that are in the lists, and two that aren't, one of which 18.0.0 could
get later. -/
theorem variation_bases :
    -- A selector; a mark that is moved; a letter that is taken apart; a mark that is composed with what is before it; and a letter and a mark that keep all of them.
    [0xFE00, 0x300, 0xC5, 0x9BE, 0x41, 0x1031].map (reference.isVariationBase ·) = [false, false, false, false, true, true] ∧
    [0xFE00, 0x300, 0xC5, 0x9BE].map (fun c => (reference.isVariationSelector c, reference.isStarter c, reference.nfdQuickCheck c, reference.nfcQuickCheck c)) = [(true, true, .Yes, .Yes), (false, false, .Yes, .Maybe), (false, true, .No, .Yes), (false, true, .Yes, .Maybe)] ∧
    [(0x30, 0xFE00), (0x23, 0xFE0F), (0x41, 0xFE00), (0x30, 0xFE05), (0xC5, 0xFE00)].map (fun (c, s) => (reference.isVariationSequence c s, (reference.assignedVariation? c s).isSome)) = [(true, true), (true, true), (true, false), (true, false), (false, false)] := by
  decide +kernel

/-- spec 061 FR2: D62 to D70, §3.7/prose-1 to §3.7/prose-3, §3.7/prose-6, §3.7.1 and §3.7.2: U+FB01 has a compatibility mapping, U+1E69 a canonical one that is applied again, and U+1E9B both, one after the other; the letter U+017F with two dots is equivalent to another one by the compatibility mappings alone. -/
theorem decompositions :
    (reference.mapping? false 0xFB01, reference.mapping? true 0xFB01, reference.mapping? false 0x1E69) = (none, some [0x66, 0x69], some [0x1E63, 0x307]) ∧
    [0xFB01, 0x1E69, 0x1E9B, 0x61].map (fun c => (reference.decomposition false [c], reference.decomposition true [c])) = [([0xFB01], [0x66, 0x69]), ([0x73, 0x323, 0x307], [0x73, 0x323, 0x307]), ([0x17F, 0x307], [0x73, 0x307]), ([0x61], [0x61])] ∧
    (reference.areEquivalent true [0x1E9B] [0x1E61], reference.areEquivalent false [0x1E9B] [0x1E61], reference.areEquivalent false [0x1E69] [0x1E61, 0x323], reference.areEquivalent true [0x1E69] [0x1E61, 0x323]) = (true, false, true, true) ∧
    [0xFB01, 0x1E69, 0x1E9B, 0x61].map (fun c => (reference.isDecomposable c, reference.isCanonicalDecomposable c, reference.isCompatibilityDecomposable c)) = [(true, false, true), (true, true, false), (true, true, true), (false, false, false)] := by
  decide +kernel

/-- spec 061 FR2: §3.7.2/prose-6: canonically equivalent texts are compatibility equivalent too, and not the other way round: U+FB01 and its two letters. -/
theorem compatible_and_not_canonical : reference.areEquivalent true [0xFB01] [0x66, 0x69] = true ∧ reference.areEquivalent false [0xFB01] [0x66, 0x69] = false := by decide +kernel

/-- spec 061 FR2: D104 to D109, §3.11.2/prose-2, §3.11.2/prose-3, §3.11.2/prose-5, §3.11.2/prose-12, §3.11.5/prose-1 to §3.11.5/prose-3: four marks in the order that their classes give: 1, 202, 220 and 230; two of one class, which stay; and marks of two letters, which aren't exchanged over the second one. -/
theorem canonical_ordering :
    [0x334, 0x327, 0x323, 0x301].map reference.canonicalCombiningClass = [1, 202, 220, 230] ∧ reference.order [0x61, 0x301, 0x323, 0x327, 0x334] = [0x61, 0x334, 0x327, 0x323, 0x301] ∧
    reference.order [0x61, 0x301, 0x300] = [0x61, 0x301, 0x300] ∧ reference.order [0x61, 0x301, 0x62, 0x323] = [0x61, 0x301, 0x62, 0x323] ∧ [9, 10, 199, 200].map isFixedPosition = [false, true, true, false] := by
  decide +kernel

/-- spec 061 FR2: D110 to D114, §3.11.6/prose-1, §3.11.6/prose-2, §3.11.6/prose-12 to §3.11.6/prose-18: what a code point without a mapping has is itself, and that is no singleton; and of the four reasons why a character isn't composed one each: in the list, a singleton, a mark that is two, and a starter whose mapping begins with a mark. U+00C5 and a syllable are primary
composites. -/
theorem exclusions :
    [0x61, 0xE000, 0xFFFE, 0x378].map (fun c => (reference.decompositionMapping c, reference.isSingleton c)) = [([0x61], false), ([0xE000], false), ([0xFFFE], false), ([0x378], false)] ∧
    [0x958, 0x2126, 0x344, 0xF73, 0xC5, 0xAC00].map (fun c => (reference.isCompositionExclusion c, reference.isSingleton c, reference.isNonStarterDecomposition c, reference.isFullCompositionExclusion c, reference.isPrimaryComposite c)) =
      [(true, false, false, true, false), (false, true, false, true, false), (false, false, true, true, false), (false, false, true, true, false), (false, false, false, false, true), (false, false, false, false, true)] := by
  decide +kernel

/-- spec 061 FR2: D115 to D117, §3.11.6/prose-19 to §3.11.6/prose-28, R1 and R2: blocked by a starter between the two, by a mark of the same class and by one of a higher one, and not by one of a lower one, nor by nothing; and compositions over a mark, one after another with the same letter, and of two starters. -/
theorem blocked_and_composed :
    [[0x62], [0x300], [0x345], [0x323], []].map (reference.isBlocked · 0x301) = [true, true, true, false, false] ∧
    reference.compose [0x61, 0x323, 0x302] = [0x1EAD] ∧ reference.compose [0x61, 0x334, 0x301] = [0xE1, 0x334] ∧ reference.compose [0x61, 0x302, 0x301] = [0x1EA5] ∧ reference.compose [0x61, 0x300, 0x301] = [0xE0, 0x301] ∧ reference.compose [0x301, 0x61, 0x301] = [0x301, 0xE1] ∧
    reference.compose [0x1100, 0x1161, 0x11A8] = [0xAC01] := by
  decide +kernel

/-- spec 061 FR2: D122 to D134, §3.12.1: a character of each of the five types; one that is none; and blocks of one or more of each part, of a syllable with more consonants, and with fillers. -/
theorem parts_of_syllables :
    [0x1100, 0x1161, 0x11A8, 0xAC00, 0xAC01, 0x61].map (fun c => (reference.isLeadingJamo c, reference.isVowelJamo c, reference.isTrailingJamo c, reference.isSyllable c)) =
      [(true, false, false, false), (false, true, false, false), (false, false, true, false), (false, false, false, true), (false, false, false, true), (false, false, false, false)] ∧
    (choseongFiller, jungseongFiller, reference.isLeadingJamo 0x115F, reference.isVowelJamo 0x1160) = (0x115F, 0x1160, true, true) ∧
    [[0x1100, 0x1161], [0x1100, 0x1100, 0x1161, 0x1161, 0x11A8, 0x11A8], [0xAC00, 0x11A8], [0xAC01], [0x115F, 0x1161], [0x1100, 0x1160]].map reference.isSyllableBlock = .replicate 6 true ∧ [[0x1161, 0x1100], [0x1100], [0x1161, 0x11A8], [0x1100, 0x11A8]].map reference.isSyllableBlock = .replicate 4 false := by
  decide +kernel

/-- spec 061 FR2: §3.12.2 and §3.12.3, by their blocks of numbers: the constants, the index and the three parts of U+D4DB, its mapping and its full decomposition, and back: from three jamo, from two, and from a syllable and a jamo; what is beyond the ranges has none. -/
theorem arithmetic_of_syllables :
    (Hangul.SBase, Hangul.LBase, Hangul.VBase, Hangul.TBase, Hangul.LCount, Hangul.VCount, Hangul.TCount, Hangul.NCount, Hangul.SCount) = (0xAC00, 0x1100, 0x1161, 0x11A7, 19, 21, 28, 588, 11172) ∧ Hangul.index? 0xD4DB = some 10459 ∧
    (10459 / 588, 10459 % 588 / 28, 10459 % 28, 0x1100 + 17, 0x1161 + 16, 0x11A7 + 15) = (17, 16, 15, 0x1111, 0x1171, 0x11B6) ∧ Hangul.mapping? 0xD4DB = some [0xD4CC, 0x11B6] ∧ Hangul.decomposition? 0xD4DB = some [0x1111, 0x1171, 0x11B6] ∧ Hangul.decomposition? 0xD4CC = some [0x1111, 0x1171] ∧
    (Hangul.compose? 0x1111 0x1171, Hangul.compose? 0xD4CC 0x11B6, reference.compose [0x1111, 0x1171, 0x11B6]) = (some 0xD4CC, some 0xD4DB, [0xD4DB]) ∧
    (Hangul.index? 0xABFF, Hangul.index? 0xD7A4, Hangul.compose? 0x1113 0x1161, Hangul.compose? 0x1100 0x1176, Hangul.compose? 0xAC00 0x11A7, Hangul.compose? 0xAC00 0x11C3, Hangul.compose? 0xAC01 0x11A8) = (none, none, none, none, none, none, none) ∧
    -- §3.12.3/prose-3: a letter or a mark between two jamo.
    (reference.compose [0x1100, 0x61, 0x1161], reference.compose [0xAC00, 0x300, 0x11A8]) = ([0x1100, 0x61, 0x1161], [0xAC00, 0x300, 0x11A8]) := by
  decide +kernel

/-- spec 061 FR8: D137 and table 3-17, its five contexts, each with a text that has it and one that hasn't: a final sigma; a mark above behind a letter with a soft dot, with a mark below between them and with one above; more above; before a dot; and behind a capital I. -/
theorem contexts :
    [([0x391], []), ([], []), ([0x391], [0x391]), ([0x301, 0x391], [0x301]), ([0x391], [0x301, 0x391]), ([0x345], []), ([0x345, 0x391], []), ([0x391], [0x345])].map (fun (b, a) => reference.isFinalSigma b a) = [true, false, false, true, false, false, true, true] ∧
    [[0x69], [0x323, 0x69], [0x301, 0x69], [0x61], []].map reference.isAfterSoftDotted = [true, true, false, false, false] ∧ [[0x301], [0x323, 0x301], [0x61, 0x301], [0x323], []].map reference.isMoreAbove = [true, true, false, false, false] ∧
    [[0x307], [0x323, 0x307], [0x301, 0x307], [0x301], []].map reference.isBeforeDot = [true, true, false, false, false] ∧ [[0x49], [0x323, 0x49], [0x301, 0x49], [0x69], []].map reference.isAfterI = [true, true, false, false, false] := by
  decide +kernel

/-- spec 061 FR8: §3.13.1/prose-1, §3.13.3/prose-3 to §3.13.3/prose-9 and §3.13.3/requirement-2: a full mapping and a simple one of the same character, one that maps to itself, a folding to two letters and to one, a letter of Cherokee that is folded to its capital, and the folding for identifiers, which takes a soft hyphen out, maps a ligature and composes at the end. -/
theorem foldings :
    (reference.toUppercase [0xDF], reference.simpleMapping .upper 0xDF, reference.toUppercase [0x31]) = ([0x53, 0x53], 0xDF, [0x31]) ∧ (reference.toCasefold [0x1E9E], reference.simpleFolding 0x1E9E, reference.toCasefold [0x3A3, 0x3C2]) = ([0x73, 0x73], 0xDF, [0x3C3, 0x3C3]) ∧
    (reference.toCasefold [0xAB70], reference.toLowercase [0x13A0]) = ([0x13A0], [0xAB70]) ∧ reference.toNFKCCasefold [0x41, 0xAD, 0xFB01, 0x41, 0x30A] = [0x61, 0x66, 0x69, 0xE5] := by
  decide +kernel

/-- spec 061 FR8: D139 to D143, §3.13.4/prose-14 and §3.13.4/prose-22, with the texts that they name, and D144 to D147, §3.13.5/requirement-1, §3.13.5/requirement-2 and §3.13.5/requirement-4: U+00C5 and the small letter with a ring apart; U+1FC3, which has U+0345 in its decomposition; and U+3392, whose letters are folded once more. -/
theorem cases_and_matches :
    (reference.isCasefoldedText [0x68, 0x65, 0x69, 0x73, 0x73], reference.isCasefoldedText [0x68, 0x65, 0x69, 0xDF]) = (true, false) ∧ [[0x31, 0x32, 0x33], [0x61, 0x62, 0x63], [0x41, 0x31, 0x32]].map (reference.isCasedText fun t => [t]) = [false, true, true] ∧
    (reference.toCasefold [0xC5], reference.toCasefold [0x41, 0x30A]) = ([0xE5], [0x61, 0x30A]) ∧ [CaselessMatching.default, .canonical].map (reference.isCaselessMatch · [0xC5] [0x41, 0x30A]) = [false, true] ∧
    reference.isCaselessMatch .canonical [0x1FC3] [0x3B7, 0x345] = true ∧ [CaselessMatching.canonical, .compatibility, .identifier].map (reference.isCaselessMatch · [0x3392] [0x6D, 0x68, 0x7A]) = [false, true, true] ∧ reference.normalize .nfkd [0x3392] = [0x4D, 0x48, 0x7A] := by
  decide +kernel

/-- spec 061 FR2: §3.6.1/prose-26, §3.6.1/prose-27, §3.6.1/prose-30 and §3.6.1/prose-31: the example of the text, a c with three marks before an a, is one sequence of four; a word joiner, an invisible plus and a soft hyphen interrupt one; and marks at the start, behind a control and behind a format character are a defective one. -/
theorem sequences_that_are_interrupted :
    reference.combiningSequences [0x63, 0x323, 0x30C, 0x301, 0x61] = [⟨0, 1, 3⟩] ∧ [0x2060, 0x2064, 0xAD].map (fun c => reference.combiningSequences [0x61, 0x323, c, 0x301]) = .replicate 3 [⟨0, 1, 1⟩, ⟨3, 0, 1⟩] ∧
    [[0x301, 0x302], [0xD, 0x301], [0x200F, 0x301], [0x61, 0x301]].map (fun t => (reference.combiningSequences t).map (·.isDefective)) = [[true], [true], [true], [false]] := by
  decide +kernel

/-- spec 061 FR2: §3.6.2/prose-9, one of each type that it names: a control code, a format character, an accent, a dependent vowel of Bengali, a virama, a medial vowel of Hangul and a composite; and a dependent vowel of Devanagari that can be one, for it says "some". -/
theorem no_variation_bases : [0x9, 0xAD, 0x301, 0x9BE, 0x94D, 0x1161, 0xE9, 0x93F].map (reference.isVariationBase ·) = .replicate 7 false ++ [true] := by decide +kernel

/-- spec 061 FR2: §3.6.2/prose-14: a variation sequence that is a whole combining sequence, one in front of a keycap, and two in one sequence, the second of which has a mark as its base: all of them are in the lists, and none of the selectors is misplaced. -/
theorem variation_sequences_in_longer_ones :
    [[0x30, 0xFE00], [0x30, 0xFE00, 0x20E3], [0x1000, 0xFE00, 0x1031, 0xFE00]].map (reference.combiningSequences ·) = [[⟨0, 1, 1⟩], [⟨0, 1, 2⟩], [⟨0, 1, 3⟩]] ∧
    [(0x30, 0xFE00), (0x1000, 0xFE00), (0x1031, 0xFE00)].all (fun (c, s) => reference.isVariationSequence c s && (reference.assignedVariation? c s).isSome) = true ∧ reference.misplacedSelectors [0x1000, 0xFE00, 0x1031, 0xFE00] = [] := by
  decide +kernel

/-- spec 061 FR2: D108 and §3.11.5/table-1: the five pairs of the table with their classes: only the last one is reorderable. -/
theorem pairs_by_table_3_15 :
    [(0x61, 0x301), (0x301, 0x61), (0x308, 0x301), (0x327, 0x301), (0x301, 0x327)].map (fun (a, b) => (reference.canonicalCombiningClass a, reference.canonicalCombiningClass b, reference.isReorderable a b)) =
      [(0, 230, false), (230, 0, false), (230, 230, false), (202, 230, false), (230, 202, true)] := by
  decide +kernel

/-- spec 061 FR2: §3.11.6/prose-3, §3.11.6/prose-9 and §3.11.6/prose-10, the three examples: the sign of ohms with its letter; U+0344, which is no starter and begins with none; and U+0F73, which is one and begins with none. -/
theorem examples_of_decompositions :
    (reference.mapping? false 0x2126, reference.isSingleton 0x2126) = (some [0x3A9], true) ∧
    (reference.mapping? false 0x344, reference.isExpanding 0x344, reference.isStarter 0x344, reference.isStarter 0x308, reference.isNonStarterDecomposition 0x344) = (some [0x308, 0x301], true, false, false, true) ∧
    (reference.mapping? false 0xF73, reference.isExpanding 0xF73, reference.isStarter 0xF73, reference.isStarter 0xF71, reference.isNonStarterDecomposition 0xF73) = (some [0xF71, 0xF72], true, true, false, true) := by
  decide +kernel

/-- spec 061 FR2: §3.11.6/prose-22, §3.11.6/prose-27 and §3.11.6/prose-28: the z of the text with four marks: the first three have no composite with it, and the fourth isn't blocked by them and has one; and the two halves of a Bengali vowel, which are both starters. -/
theorem compositions_over_marks :
    [0x335, 0x327, 0x324, 0x301].map (fun c => (reference.canonicalCombiningClass c, reference.composite? 0x7A c)) = [(1, none), (202, none), (220, none), (230, some 0x17A)] ∧ reference.isBlocked [0x335, 0x327, 0x324] 0x301 = false ∧
    reference.isNonBlockedPair [0x7A, 0x335, 0x327, 0x324, 0x301] = true ∧ reference.compose [0x7A, 0x335, 0x327, 0x324, 0x301] = [0x17A, 0x335, 0x327, 0x324] ∧
    [0x9C7, 0x9BE].map (fun c => (reference.generalCategory c, reference.isStarter c)) = [(.Mc, true), (.Mc, true)] ∧ reference.compose [0x995, 0x9C7, 0x9BE] = [0x995, 0x9CB] := by
  decide +kernel
```
