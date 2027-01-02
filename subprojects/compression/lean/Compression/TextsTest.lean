import Compression.Brotli.Stream
import Compression.ChecksumTest
import Compression.Gen.Brotli.Examples
import Compression.Gen.Brotli.SharedExamples
import Compression.Gen.Deflate.Examples
import Compression.Gen.Gzip.Examples
import Compression.Gen.Zlib.Examples
import Compression.Gen.Zstd.Examples
import Compression.Gzip
import Compression.Steps
import Compression.Test
import Compression.Zlib
import Compression.Zstd.Frame

/-!
# The examples that the texts give

What the RFCs print as examples is generated from them (`Compression/Gen/*/Examples.lean`), and the definitions give the same.
-/

namespace Compression.TextsTest

/-! ## How data are stored (RFC 1950 §2.1, RFC 1951 §3.1, RFC 1952 §2.1, RFC 7932 §1.5) -/

/-- spec 062 FR1: the number 520 in two bytes: in RFC 1951, 1952 and 7932 "with the least-significant byte first", and in a zlib
stream "stored with the MOST-significant byte first" (RFC 1950 §2.1). -/
theorem numbers_are_stored_as_drawn :
    let little (example_ : List UInt8 × Nat) := (Reader.number 16 : Reader Unit Nat) ⟨example_.1.toArray⟩ 0 = .ok example_.2 16
    little Gen.Deflate.Examples.stored ∧ little Gen.Gzip.Examples.stored ∧ little Gen.Brotli.Examples.stored ∧ little Gen.Brotli.SharedExamples.stored ∧
    (Reader.bigEndian 2 0 : Reader Unit Nat) ⟨Gen.Zlib.Examples.stored.1.toArray⟩ 0 = .ok Gen.Zlib.Examples.stored.2 16 := by
  decide +kernel

/-- spec 062 FR1: RFC 7932 §1.5.1 and RFC 9841 §1.5.1: two numbers, two prefix codes and another number are "packed into bytes" from right to left,
prefix codes "starting with the most significant bit of the code" (RFC 7932), "starting with the MSB of the code" (RFC 9841). -/
theorem elements_are_packed_as_drawn :
    let isPacked (bytes : List UInt8) (integers : List (Nat × Nat)) (prefixCodes : List (List Nat)) : Prop :=
      let numbers := integers.map fun (bits, value) => (value, bits)
      Test.stream (numbers.take 2 ++ prefixCodes.flatten.map (·, 1) ++ numbers.drop 2) = ⟨bytes.toArray⟩
    (let ⟨packed, integers, codes⟩ := (Gen.Brotli.Examples.packed, Gen.Brotli.Examples.integers, Gen.Brotli.Examples.prefixCodes); isPacked packed integers codes) ∧
    (let ⟨packed, integers, codes⟩ := (Gen.Brotli.SharedExamples.packed, Gen.Brotli.SharedExamples.integers, Gen.Brotli.SharedExamples.prefixCodes); isPacked packed integers codes) := by
  decide +kernel

/-- spec 062 FR1: RFC 1950 §2.2: with every CMF and all other bits of FLG there is a FCHECK "such that CMF and FLG, when viewed as
a 16-bit unsigned integer stored in MSB order (CMF*256 + FLG), is a multiple of 31". And FLEVEL is in FLG above FDICT. -/
theorem every_header_of_zlib_has_check_bits :
    (∀ cmf < 256, ∀ rest < 8, ∃ check < 2 ^ Gen.Zlib.FCHECK.count,
      let flg := 2 ^ Gen.Zlib.FCHECK.count * rest + check
      Gen.Zlib.FCHECK.of flg = check ∧ (256 * cmf + flg) % Gen.Zlib.checkMultiple = 0) ∧
    [0x7801, 0x785E, 0x789C, 0x78DA].map (fun head => Zlib.levelOf? ⟨#[(head / 256).toUInt8, head.toUInt8]⟩) =
      [some .fastest, some .fast, some .normal, some .maximum] ∧
    -- With a dictionary, and without the right check bits.
    Zlib.levelOf? ⟨#[0x78, 0xBB, 0, 0, 0, 1]⟩ = some .normal ∧ Zlib.levelOf? ⟨#[0x78, 0x9D]⟩ = none := by
  decide +kernel

/-! ## Prefix codes (RFC 1951 §3.2.1, §3.2.2, RFC 7932 §3.1, §3.2) -/

/-- The symbols that some codes give, one after the other, with the tree of the codes: 0 for the first one, and so on. -/
def symbolsOf (codes : List (List Nat)) : Option (List Nat) := do
  let tree ← Tree.insertAll (codes.zipIdx.map fun (code, s) => (s, code.map (· = 1))) .unused
  guard tree.isComplete
  let data := Test.stream (codes.flatten.map (·, 1))
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | left + 1, pos => match (tree.read : Reader Unit (Option Nat)) data pos with
      | .ok (some s) pos => s :: go left pos
      | _ => []
  return go codes.length 0

/-- The codes by their lengths, as lists of bits. -/
def codesFrom (lengths : List Nat) : List (List Nat) := (codesOf 15 lengths).map fun (_, code) => code.map Bool.toNat

/-- spec 062 FR1: the tree that is drawn in RFC 1951 §3.2.1 and RFC 7932 §3.1 is that of its codes, and "A parser can decode the
next symbol from an encoded input stream by walking down the tree from the root" (RFC 1951 §3.2.1). -/
theorem the_drawn_tree_reads_its_codes :
    Gen.Brotli.Examples.treeCodes = Gen.Deflate.Examples.treeCodes ∧
    symbolsOf Gen.Deflate.Examples.treeCodes = some [0, 1, 2, 3] := by
  decide +kernel

/-- spec 062 FR1: RFC 1951 §3.2.2, RFC 7932 §3.2: the codes of ABCD and of ABCDEFGH from their lengths, with bl_count after step 1
and next_code after step 2, by the C code of the text and by the recursion that the decoders use. -/
theorem codes_are_those_of_the_examples :
    let lengths := Gen.Deflate.Examples.lengths
    let next := (Gen.Deflate.step2 (blCount 4 lengths) (.replicate 5 0) 4).2
    codesFrom Gen.Deflate.Examples.lengthsByRules = Gen.Deflate.Examples.codesByRules ∧
    codesFrom lengths = Gen.Deflate.Examples.codes ∧
    (Gen.Deflate.Examples.counts.all fun (length, count) => (blCount 4 lengths)[length]! = count) = true ∧
    (Gen.Deflate.Examples.nextCodes.all fun (length, code) => next[length]! = code) = true ∧
    withLengths 0 lengths (codesByText 4 lengths).toList =
      Gen.Deflate.Examples.codes.zipIdx.map fun (code, s) => (s, code.length, valueOf (code.map (· = 1))) := by
  decide +kernel

/-- spec 062 FR1: the smallest code of each length by the recursion that the decoders use is next_code of the example, also when a symbol has no code, for "bl_count[0] = 0" (RFC 1951 §3.2.2). -/
theorem smallest_codes_are_those_of_the_example :
    smallestCodes Gen.Deflate.Examples.lengths 4 1 0 = Gen.Deflate.Examples.nextCodes.map (·.2) ∧
    smallestCodes (Gen.Deflate.Examples.lengths ++ [0, 0]) 4 1 0 = Gen.Deflate.Examples.nextCodes.map (·.2) := by
  decide +kernel

/-- spec 062 FR1: the steps of RFC 1951 §3.2.2 by themselves: bl_count for each N up to MAX_BITS, and the codes. "Codes that are never used (which have a bit length of zero) must not be assigned a value", and stay as they are. -/
theorem steps_by_themselves :
    blCount 4 Gen.Deflate.Examples.lengths = #[0, 0, 1, 5, 2] ∧ codesByText 2 [0, 1, 0, 2, 2] = #[0, 0, 0, 2, 3] ∧
    withLengths 5 [0, 1, 2] [7, 7, 7] = [(6, 1, 1), (7, 2, 3)] := by
  decide +kernel

/-- spec 062 FR1: RFC 7932 §3.2 has the examples of RFC 1951 §3.2.2. -/
theorem both_texts_have_the_same_examples :
    Gen.Brotli.Examples.lengthsByRules = Gen.Deflate.Examples.lengthsByRules ∧
    Gen.Brotli.Examples.codesByRules = Gen.Deflate.Examples.codesByRules ∧
    Gen.Brotli.Examples.lengths = Gen.Deflate.Examples.lengths ∧ Gen.Brotli.Examples.counts = Gen.Deflate.Examples.counts ∧
    Gen.Brotli.Examples.nextCodes = Gen.Deflate.Examples.nextCodes ∧ Gen.Brotli.Examples.codes = Gen.Deflate.Examples.codes := by
  decide +kernel

/-! ## Codes, numbers and blocks in sentences -/

/-- The bits of a stream: codes with the numbers after them, the least-significant bit first, each in some bits. -/
def written (codes : List (Nat × List Bool)) (symbols : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  symbols.flatMap fun (s, more, bits) => ((codes.lookup s).getD []).map (fun bit => (bit.toNat, 1)) ++ [(more, bits)]

/-- spec 062 FR8: RFC 1951 §3.2.7: "Codes 8, 16 (+2 bits 11), 16 (+2 bits 10) will expand to 12 code lengths of 8 (1 + 6 + 5)".
The code has a bit for each of the two. -/
theorem repeated_lengths_of_deflate :
    let (symbols, count, length) := Gen.Deflate.Examples.repeated
    let codes := codesOf 7 ((List.range 19).map fun s => if s = 8 || s = 16 then 1 else 0)
    let data := Test.stream (written codes (symbols.map fun (s, more) => (s, more, if s = 16 then 2 else 0)))
    ((Tree.insertAll codes .unused).bind fun tree => match tree with
      | .node zero one => match Deflate.readLengths ⟨zero, one⟩ count 0 [] data 0 with | .ok lengths _ => some lengths | _ => none
      | _ => none) = some (List.replicate count length) := by
  decide +kernel

/-- spec 062 FR10: RFC 7932 §3.5: "Codes 7, 16 (+2 bits 11), 16 (+2 bits 10) will expand to 22 code lengths of 7 (1 + 4 * (6 - 2)
+ 5)". Behind them the rest of the code is used up, by 8 lengths of 7 more and three of 2. -/
theorem repeated_lengths_of_brotli :
    let (symbols, count, length) := Gen.Brotli.Examples.repeated
    let codes := codesOf 5 ((List.range 18).map fun s => if s = 7 then 1 else if s = 16 || s = 1 then 2 else 0)
    let data := Test.stream (written codes ((symbols.map fun (s, more) => (s, more, if s = 16 then 2 else 0)) ++
      List.replicate (128 - 64 - count) (length, 0, 0) ++ [(1, 0, 0)]))
    ((Full.ofLengths? 5 ((List.range 18).map fun s => if s = 7 then 1 else if s = 16 || s = 1 then 2 else 0)).bind fun code =>
      match Brotli.readLengths code 100 0 0 8 {} [] data 0 with | .ok lengths _ => some (lengths.take count) | _ => none) =
      some (List.replicate count length) := by
  decide +kernel

/-- What a reader finds in some bits, and how many it takes. -/
def reads {α : Type} (r : Reader Brotli.Error α) (bits : List Nat) : Option (α × Nat) :=
  match r (Test.stream (bits.map (·, 1))) 0 with
  | .ok a pos => some (a, pos)
  | _ => none

/-- spec 062 FR10: RFC 7932 §7.3, "so 01001 is 5", §9.2, "so 0110111 has the value 12", and §3.4, "for the alphabet of literal
bytes, ALPHABET_BITS is 8". -/
theorem numbers_of_brotli :
    let (runs, five) := Gen.Brotli.Examples.runs
    let (count, twelve) := Gen.Brotli.Examples.count
    reads Brotli.readRuns runs = some (five, runs.length) ∧ reads Brotli.readRuns [0] = some (0, 1) ∧
    reads Brotli.readCount count = some (twelve, count.length) ∧
    Brotli.Alphabet.bits { size := Gen.Brotli.literalAlphabet } = Gen.Brotli.Examples.literalBits := by
  decide +kernel

/-- spec 062 FR1: the extra bits of the example in RFC 1951 §3.2.5, with its correction, erratum 7764: read as every number is,
they have the value that it says, and in the other order they do not. -/
theorem extra_bits_are_numbers :
        let (bits, value) := Gen.Deflate.Examples.extraBits
    (Reader.number 4 : Reader Unit Nat) (Test.stream (bits.map (·, 1))) 0 = .ok value 4 ∧
    (Reader.number 4 : Reader Unit Nat) (Test.stream (bits.reverse.map (·, 1))) 0 ≠ .ok value 4 := by
  decide +kernel

/-- The bits of an element of the example's layout. The symbols of each category have the codes that `exampleHeader` gives them,
and a block switch has a bit for its type and two for its count less 1. -/
def bitsOfElement : Nat × Nat × Nat → List Nat
  | (0, s, 0) => [1 - s % 2]
  | (1, s, 0) => [[0], [1, 0], [0], [1, 0], [1, 1], [1, 1]][s]!
  | (2, s, 0) => [[], [0], [1, 0], [1, 1]][s]!
  | (_, type, count) => [type, (count - 1) % 2, (count - 1) / 2]

/-- The header of a stream for the example of RFC 7932 §2: two block types for each category, with the first blocks of the
example, and for each type a code of its own, so that a symbol with the wrong type is another one. The literals L0 to L5 are "a"
to "f": the first type has "a", "b" and "f", and the second one "c", "d" and "e". IaC0 to IaC3 have 3, 0, 2 and 1 literals and
copy two bytes. D0 is the last distance less 1, and D1 to D3 are the last one, one more, and two less. -/
def exampleHeader : List (Nat × Nat) :=
  let simple (bits : Nat) (symbols : List Nat) : List (Nat × Nat) := (1, 2) :: (symbols.length - 1, 2) :: symbols.map ((·, bits))
  let first (category : Nat) : Nat := (Gen.Brotli.Examples.firstBlocks[category]!).2
  -- The symbols 2 and 3 are the block types 0 and 1, and the count's code 0 is 1 to 4 with two extra bits.
  let types (category : Nat) := (1, 4) :: simple 2 [2, 3] ++ simple 5 [0] ++ [(first category - 1, 2)]
  let map (each : Nat) := (1, 4) :: (0, 1) :: simple 1 [0, 1] ++ [(0, each), (2 ^ each - 1, each), (0, 1)]
  [(0, 1), (1, 1), (0, 1), (0, 2), (13, 16)] ++ types 1 ++ types 0 ++ types 2 ++ [(0, 6), (0, 4)] ++ map 64 ++ map 4 ++
    simple 8 [97, 98, 102] ++ simple 8 [99, 100, 101] ++ simple 10 [128, 152] ++ simple 10 [136, 144] ++
    simple 6 [4] ++ simple 6 [0, 5, 6]

/-- spec 062 FR10: RFC 7932 §2: the "physical layout" of the example, as a stream: "abc", "ab" from 3 before, "ca" from 3 before,
"de", "ca" from 4 before, "f", and "af" from 2 before. "In this example, note that DBlockSwitch(1, 3) immediately precedes the
next required distance, D1. It does not follow the last distance of the previous block, D0": when it does, or when there is no
switch, the stream is another one. -/
theorem layout_of_a_meta_block :
    let layout := Gen.Brotli.Examples.layout
    let decoded (layout : List (Nat × Nat × Nat)) :=
      Brotli.decode (Test.stream (exampleHeader ++ (layout.flatMap bitsOfElement).map (·, 1)))
    let switch := (2, 1, 3)
    let after := layout.flatMap fun x => if x = switch then [] else if x = (2, 0, 0) then [x, switch] else [x]
    ((decoded layout).output, (decoded layout).ended) = ("abcabcadecafaf".toUTF8, .done) ∧
    after.length = layout.length ∧ (decoded after).output ≠ "abcabcadecafaf".toUTF8 ∧
    (decoded (layout.filter (·.2.2 = 0))).output ≠ "abcabcadecafaf".toUTF8 := by
  decide +kernel

/-! ## Zstandard (RFC 8878) -/

open Zstd in
/-- spec 062 FR11: the tables that the default distributions give are those of appendix A, without the first row of each, which
erratum 6441 takes out. -/
theorem default_tables_are_those_of_the_standard :
    let shown (t : Table) := t.cells.toList.map fun c => (c.symbol, c.bits, c.base)
    shown predefined.literalsLengths = Gen.Zstd.literalsLengthTable ∧
    shown predefined.matchLengths = Gen.Zstd.matchLengthTable ∧
    shown predefined.offsets = Gen.Zstd.offsetTable := by
  decide +kernel

/-- Whether a reader of values from 0 to `most` reads each value of a row of table 20 so. -/
def readsRow (most : Nat) (row : Nat × Nat × Nat × Nat) : Bool :=
  let (first, last, value, bits) := row
  (List.range (last + 1 - first)).all fun i => Zstd.readValue most ⟨#[(first + i).toUInt8]⟩ 0 == .ok (value + i) bits

/-- spec 062 FR11: "presuming values from 0 to 157, inclusive, are possible" (RFC 8878 §4.1.1): what each of the 256 values of a
byte is read as, and with how many bits. -/
theorem small_values_take_a_bit_less :
    Gen.Zstd.smallValues.all (readsRow 157) = true ∧ (Gen.Zstd.smallValues.map fun row => row.2.1 + 1 - row.1).sum = 256 := by
  decide +kernel

open Zstd in
/-- spec 062 FR11: the five states of a symbol with the probability 5, in a table with an accuracy log of 7 (RFC 8878 §4.1.1). -/
theorem states_take_their_width_from_the_baseline :
    ((assign 7 (List.replicate 5 0) #[5] #[]).toList.map fun c => (c.bits, c.base)) = Gen.Zstd.fiveStates := by
  decide +kernel

/-- What a prefix code gives for all numbers of its longest codes, by its codes in their order. -/
def cellsOf (depth : Nat) (codes : List (Nat × List Nat)) : List (Nat × Nat) :=
  codes.flatMap fun (s, code) => List.replicate (2 ^ (depth - code.length)) (s, code.length)

open Zstd in
/-- spec 062 FR11: the example of RFC 8878 §4.2.1: from its Number_of_Bits to its weights and back, "Weight[5] = 16 - 15 = 1",
which is left out, and its prefix codes. -/
theorem weights_give_the_codes_of_the_standard :
    let weights := Gen.Zstd.treeWeights
    let depth := Gen.Zstd.treeDepth
    let shown (code : Huffman) := (code.depth, code.cells.toList.map fun (s, bits) => (s.toNat, bits))
    (Huffman.of 11 weights.toArray).toOption.map shown = some (depth, cellsOf depth Gen.Zstd.treeCodes) ∧
    Gen.Zstd.treeLengths.map (Gen.Zstd.Weight depth) = weights ++ [1] ∧
    (weights ++ [1]).map (Gen.Zstd.Number_of_Bits depth) = Gen.Zstd.treeLengths := by
  decide +kernel

open Zstd in
/-- spec 062 FR11: the literal sequence "0145" and its stream (RFC 8878 §4.2.2). Another marker, one symbol less, or one more,
does not take all of the bits. -/
theorem symbols_take_all_of_their_stream :
    let (literals, stream) := Gen.Zstd.stream
    let read (count : Nat) (stream : List UInt8) := do
      let code ← Huffman.of 11 Gen.Zstd.treeWeights.toArray
      readStream code ⟨stream.toArray⟩ count .empty
    (read 4 stream).toOption = some ⟨literals.toArray⟩ ∧ (read 4 [0x01, 0x1D]).toOption = none ∧
    (read 3 stream).toOption = none ∧ (read 5 stream).toOption = none ∧ (read 0 [0x01]).toOption = some .empty ∧
    (read 0 []).toOption = none := by
  decide +kernel

open Zstd in
/-- spec 062 FR11: the offsets that repeat, after each sequence of RFC 8878 §3.1.1.5, table 18, with its errata 6442 and 8085.
After them the last case of all, which the table has not: Repeated_Offset3 for a sequence without literals. -/
theorem offsets_repeat_as_in_the_standard :
    let next := fun ((r, seen) : Recent × List (Nat × Nat × Nat × Nat × Nat)) (value, length, _) =>
      let r := (r.resolve value length).2
      (r, seen ++ [(value, length, r.first, r.second, r.third)])
    let (last, seen) := Gen.Zstd.repeatedOffsets.foldl next (.start, [])
    seen = Gen.Zstd.repeatedOffsets ∧ (last.resolve 2 0).2 = ⟨1111, 2222, 2221⟩ := by
  decide +kernel

end Compression.TextsTest
