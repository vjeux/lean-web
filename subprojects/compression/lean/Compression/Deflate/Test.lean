import Compression.Gzip
import Compression.Test
import Compression.Zlib

/-!
# Tests of DEFLATE, zlib and gzip

Small streams that the kernel decodes.
-/

namespace Compression.Deflate.Test

/-- "Hello" -/
def hello : ByteArray := ⟨#[0x48, 0x65, 0x6C, 0x6C, 0x6F]⟩

/-- spec 062 FR1: the DEFLATE streams of RFC 7692 §7.2.3, which all are "Hello": in a block with the fixed codes, in a block
without compression, and in the last block of a stream. The first two have no last block, so the decoder is ready for more. -/
theorem hello_in_every_kind_of_block :
    decode ⟨#[0xF2, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00, 0x00, 0x00, 0xFF, 0xFF]⟩ = ⟨hello, 11, .needsInput⟩ ∧
    decode ⟨#[0x00, 0x05, 0x00, 0xFA, 0xFF, 0x48, 0x65, 0x6C, 0x6C, 0x6F, 0x00]⟩ = ⟨hello, 10, .needsInput⟩ ∧
    decode ⟨#[0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00, 0x00]⟩ = ⟨hello, 7, .done⟩ := by
  decide +kernel

/-- spec 062 FR1: the two blocks in one message of RFC 7692 §7.2.3.5, with an empty one between them. -/
theorem hello_in_two_blocks :
    decode ⟨#[0xF2, 0x48, 0x05, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xCA, 0xC9, 0xC9, 0x07, 0x00, 0x00, 0x00, 0xFF, 0xFF]⟩ =
      ⟨hello, 17, .needsInput⟩ := by
  decide +kernel

/-- spec 062 FR1, FR4, FR9, FR12: in RFC 7692 §7.2.3.2 two messages share a window: the second one goes on where the first
one stopped, and is a copy of what came before it. -/
theorem hello_again :
    let first : ByteArray := ⟨#[0xF2, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00, 0x00, 0x00, 0xFF, 0xFF]⟩
    let both := first ++ ⟨#[0xF2, 0x00, 0x11, 0x00, 0x00, 0x00, 0x00, 0xFF, 0xFF]⟩
    let F := format .standard .empty
    let stop := F.runFrom {} first 0 .empty F.start
    stop.why = .needsInput ∧ (stop.goOn F {} both).out = hello ++ hello := by
  decide +kernel

/-- spec 062 FR1, FR8: "if the last 2 bytes decoded have values X and Y, a string reference with <length = 5, distance = 2> adds
X,Y,X,Y,X to the output stream" (RFC 1951 §3.2.3). -/
theorem a_copy_may_overlap_itself : Piece.add ⟨#[1, 2, 3]⟩ (.copy 5 2) = ⟨#[1, 2, 3, 2, 3, 2, 3, 2]⟩ := by decide +kernel

/-- spec 062 FR1: streams in which two errata of RFC 1951 matter, which are corrections here (DIFFERENCES.md). In the first one
the extra bits of a length are 1 and 0. By erratum 7764 the first one of them is the lowest, so that is 1 and the length is 19 +
1; as §3.2.5 has it, it would be 19 + 2. In the second one the only distance code has a length of 0. By erratum 8429 the block has
no distances then; §3.2.7 speaks of a code of zero bits. zlib decodes both like this. -/
theorem errata_of_deflate :
    decode ⟨#[0x4B, 0x4C, 0x4A, 0xC6, 0x86, 0x00]⟩ = ⟨"abcabcabcabcabcabcabcab".toUTF8, 6, .done⟩ ∧
    decode ⟨#[0x05, 0xC0, 0x01, 0x09, 0, 0, 0, 0, 0x90, 0xAD, 0xFE, 0x9F, 0x10, 0x04]⟩ = ⟨"aaaa".toUTF8, 14, .done⟩ := by
  decide +kernel

/-- spec 062 FR1: the first and the last code of each row of the table of RFC 1951 §3.2.6. -/
theorem fixed_codes_of_the_standard :
    let code (s : Nat) : Option (List Nat) := (codesOf 15 fixedLiterals)[s]?.map fun (_, code) => code.map Bool.toNat
    code 0 = some [0, 0, 1, 1, 0, 0, 0, 0] ∧ code 143 = some [1, 0, 1, 1, 1, 1, 1, 1] ∧
    code 144 = some [1, 1, 0, 0, 1, 0, 0, 0, 0] ∧ code 255 = some [1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    code 256 = some [0, 0, 0, 0, 0, 0, 0] ∧ code 279 = some [0, 0, 1, 0, 1, 1, 1] ∧
    code 280 = some [1, 1, 0, 0, 0, 0, 0, 0] ∧ code 287 = some [1, 1, 0, 0, 0, 1, 1, 1] := by
  decide +kernel

/-- How the decoding of a stream ends, and how many bytes come out before. -/
def ending (data : ByteArray) : End Error × Nat := let d := decode data; (d.ended, d.output.size)

/-- spec 062 FR7, FR8: a stream for each thing that makes one malformed. -/
theorem every_error_has_a_name :
    ending ⟨#[0x07]⟩ = (.error .reservedBlockType, 0) ∧
    ending ⟨#[0x01, 0x2C, 0x00, 0xFF, 0xFF]⟩ = (.error .storedLengths, 0) ∧
    ending ⟨#[0xFD, 0x02, 0x00]⟩ = (.error .tooManySymbols, 0) ∧
    ending ⟨#[0x0D, 0x09, 0x02, 0x00]⟩ = (.error .codeLengthCode, 0) ∧
    ending ⟨#[0x55, 0xC0, 0x81, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90, 0x79, 0xE3, 0x02, 0x10]⟩ = (.error .lengthRepeat, 0) ∧
    ending ⟨#[0x55, 0xC3, 0x01, 0x01, 0x00, 0x00, 0x00, 0x40, 0xA0, 0xC1, 0x8D, 0xEE, 0x90, 0x88, 0x32]⟩ =
      (.error .noEndOfBlock, 0) ∧
    ending ⟨#[0x05, 0xC1, 0x81, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90, 0x4D, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x02]⟩ =
      (.error .literalLengths, 0) ∧
    ending ⟨#[0x05, 0xC7, 0x21, 0x01, 0x00, 0x00, 0x00, 0x00, 0x90, 0xFF, 0x83, 0x75, 0x01, 0x08]⟩ =
      (.error .distanceLengths, 0) ∧
    ending ⟨#[0x1B, 0x07, 0x00]⟩ = (.error .literalCode, 0) ∧
    ending ⟨#[0x03, 0x7E]⟩ = (.error .distanceCode, 0) ∧
    ending ⟨#[0xF3, 0x48, 0x05, 0x52]⟩ = (.error .distanceTooFar, 2) := by
  decide +kernel

/-- spec 062 FR1: which codes of a block the text has (§3.2.7): a whole one, with lengths up to 15; a single code "of one bit", which leaves the other bit unused; and none at all, "One distance code of zero bits". A code that leaves more unused is none, be it one of two bits or
two codes, and neither is one with too many symbols. -/
theorem codes_of_a_block :
    let taken (lengths : List Nat) := (codeOf lengths).isSome
    -- 1, 2, … 14, 15 and 15 once more: a whole code.
    let long := (List.range 15).map (· + 1) ++ [15]
    [long, [1, 1], [2, 2, 2, 2], [0, 1], [1], [0, 0], []].map taken = [true, true, true, true, true, true, true] ∧
    [[2], [1, 2], [1, 3], [2, 2, 2], [1, 1, 1], (List.range 15).map (· + 1)].map taken = [false, false, false, false, false, false] := by
  decide +kernel

/-- spec 062 FR1: the code for lengths (§3.2.7): "3-bit integers (0-7)", so one whose lengths are 1 to 7 and 7 once more is whole. One that leaves bits unused is none, also when it has one symbol. And when every length is 0 each bit is a length of 0, which is what zlib does
(`docs/open-points.md`): a block then ends with its code for the end missing. -/
theorem codes_for_lengths :
    let read (lengths : List Nat) (data : ByteArray) : Option (Option Nat × Nat) := match (do (← codeLengthCode lengths).read : Reader Error (Option Nat)) data 0 with
      | .ok s pos => some (s, pos)
      | _ => none
    read [1, 2, 3, 4, 5, 6, 7, 7] ⟨#[0x7F]⟩ = some (some 7, 7) ∧ read [1, 2, 3, 4, 5, 6, 7, 7] ⟨#[0x3F]⟩ = some (some 6, 7) ∧ read [1, 2, 3, 4, 5, 6, 7, 7] ⟨#[0]⟩ = some (some 0, 1) ∧
    read [1] ⟨#[0]⟩ = none ∧ read [1, 2] ⟨#[0]⟩ = none ∧ read [1, 1, 1] ⟨#[0]⟩ = none ∧
    read [0, 0, 0] ⟨#[0]⟩ = some (some 0, 1) ∧ read [0, 0, 0] ⟨#[1]⟩ = some (some 0, 1) := by
  decide +kernel

/-- spec 062 FR1: a sequence of lengths by a code in which 15, 16, 17 and 18 have two bits each: "16: Copy the previous code length 3 - 6 times", "17: Repeat a code length of 0 for 3 - 10 times" and "18: Repeat a code length of 0 for 11 - 138 times" (§3.2.7), each with the fewest and the most, and a
repeat that there is nothing before or that goes over the end. -/
theorem lengths_of_a_block :
    let read (left : Nat) (fields : List (Nat × Nat)) : Option (List Nat) :=
      match (do readLengths (← codeLengthCode (List.replicate 15 0 ++ [2, 2, 2, 2])) left 0 [] : Reader Error (List Nat)) (Test.stream fields) 0 with
      | .ok lengths _ => some lengths
      | _ => none
    -- The codes of two bits, whose first bit is the lowest: 15 is 00, 16 is 01, 17 is 10, 18 is 11.
    let (l15, l16, l17, l18) := ((0, 2), (2, 2), (1, 2), (3, 2))
    read 4 [l15, l16, (0, 2)] = some (List.replicate 4 15) ∧ read 7 [l15, l16, (3, 2)] = some (List.replicate 7 15) ∧ read 4 [l17, (0, 3), l15] = some [0, 0, 0, 15] ∧
    read 10 [l17, (7, 3)] = some (List.replicate 10 0) ∧ read 11 [l18, (0, 7)] = some (List.replicate 11 0) ∧ read 139 [l18, (127, 7), l15] = some (List.replicate 138 0 ++ [15]) ∧
    read 7 [l17, (0, 3), l16, (0, 2), l15] = some [0, 0, 0, 0, 0, 0, 15] ∧
    read 4 [l16, (0, 2)] = none ∧ read 3 [l15, l16, (0, 2)] = none ∧ read 9 [l17, (7, 3)] = none := by
  decide +kernel

/-- spec 062 FR13: a block with 30, 31 and 32 distance codes, of which the first one is used: "aaaa". The text allows all three,
and zlib only the first (DIFFERENCES.md). -/
theorem distance_codes_by_rules :
    let stream (a b : UInt8) : ByteArray := ⟨#[0x0D, a, 0x81, 0, 0, 0, 0, 0x80, 0x20, 0xD6, 0xFC, 0x25, 0x3E, b, 0x0B]⟩
    let text : ByteArray := ⟨#[0x61, 0x61, 0x61, 0x61]⟩
    (∀ rules ∈ [Rules.standard, .zlib], decode (stream 0xDD 0x12) {} rules = ⟨text, 15, .done⟩) ∧
    ∀ data ∈ [stream 0xDE 0x13, stream 0xDF 0x14],
      decode data = ⟨text, 15, .done⟩ ∧ decode data {} .zlib = ⟨.empty, 0, .error .tooManySymbols⟩ := by
  decide +kernel

/-- spec 062 FR1, FR7: "Hello" in a zlib stream, with its Adler-32, and the errors of the wrapper and of what is in it. -/
theorem zlib_streams :
    let body : ByteArray := ⟨#[0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00]⟩
    let stream (head tail : ByteArray) := Zlib.decode (head ++ body ++ tail)
    stream ⟨#[0x78, 0x9C]⟩ ⟨#[0x05, 0x8C, 0x01, 0xF5, 0x00]⟩ = ⟨hello, 13, .done⟩ ∧
    stream ⟨#[0x78, 0x9C]⟩ ⟨#[0x05, 0x8C, 0x01]⟩ = ⟨hello, 9, .needsInput⟩ ∧
    stream ⟨#[0x78, 0x9C]⟩ ⟨#[0x05, 0x8C, 0x01, 0xF4]⟩ = ⟨hello, 9, .error .dataCheck⟩ ∧
    stream ⟨#[0x78, 0x9D]⟩ .empty = ⟨.empty, 0, .error .headerCheck⟩ ∧
    stream ⟨#[0x77, 0x85]⟩ .empty = ⟨.empty, 0, .error .method⟩ ∧
    stream ⟨#[0x88, 0x1C]⟩ .empty = ⟨.empty, 0, .error .windowSize⟩ ∧
    stream ⟨#[0x78, 0xBB]⟩ .empty = ⟨.empty, 0, .error .dictionary⟩ ∧
    (Zlib.decode ⟨#[0x78, 0x9C, 0x07]⟩).ended = .error (.deflate .reservedBlockType) := by
  decide +kernel

/-- spec 062 FR2: a stream that asks for a larger window than a limit allows is not read. CINFO is 7 in the one, for 32 KiB, and
0 in the other, for 256 bytes. -/
theorem zlib_windows :
    let body : ByteArray := ⟨#[0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00, 0x05, 0x8C, 0x01, 0xF5]⟩
    let large : ByteArray := ⟨#[0x78, 0x9C]⟩ ++ body
    let small : ByteArray := ⟨#[0x08, 0x1D]⟩ ++ body
    Zlib.decode large { window := some 32768 } = ⟨hello, 13, .done⟩ ∧
    Zlib.decode large { window := some 32767 } = ⟨.empty, 2, .limit .window⟩ ∧
    Zlib.decode small { window := some 256 } = ⟨hello, 13, .done⟩ ∧
    Zlib.decode small { window := some 255 } = ⟨.empty, 2, .limit .window⟩ := by
  decide +kernel

/-- spec 062 FR1, FR9: a preset dictionary (RFC 1950 §2.2), which the copies reach past the beginning of the output. -/
theorem zlib_dictionary :
    let data : ByteArray := ⟨#[0x78, 0xBB, 0x05, 0x8C, 0x01, 0xF5, 0xF3, 0x00, 0x11, 0x00, 0x05, 0x8C, 0x01, 0xF5]⟩
    Zlib.decode data (dictionaries := [hello]) = ⟨hello, 14, .done⟩ ∧
    Zlib.decode data = ⟨.empty, 0, .error .dictionary⟩ := by
  decide +kernel

/-- spec 062 FR1, FR7: a member with every field of the header (RFC 1952 §2.3), and the errors of the wrapper and of what is in
it. -/
theorem gzip_members :
    let head : ByteArray := ⟨#[0x1F, 0x8B, 0x08, 0x1F, 0, 0, 0, 0, 0, 0xFF, 2, 0, 7, 8, 0x61, 0, 0x62, 0x63, 0, 0xD8, 0xDD]⟩
    let body : ByteArray := ⟨#[0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00]⟩
    let tail : ByteArray := ⟨#[0x82, 0x89, 0xD1, 0xF7, 5, 0, 0, 0]⟩
    Gzip.decode (head ++ body ++ tail) = ⟨hello, 36, .done⟩ ∧
    (Gzip.decode (head.set! 19 0xD9 ++ body ++ tail)).ended = .error .headerCheck ∧
    (Gzip.decode (head ++ body ++ tail.set! 0 0)).ended = .error .dataCheck ∧
    (Gzip.decode (head ++ body ++ tail.set! 4 4)).ended = .error .lengthCheck ∧
    (Gzip.decode ⟨#[0x1F, 0x8C]⟩).ended = .error .identification ∧
    (Gzip.decode ⟨#[0x1F, 0x8B, 0x07, 0x00]⟩).ended = .error .method ∧
    (Gzip.decode ⟨#[0x1F, 0x8B, 0x08, 0x20]⟩).ended = .error .reservedFlags ∧
    (Gzip.decode (head ++ ⟨#[0x07]⟩)).ended = .error (.deflate .reservedBlockType) := by
  decide +kernel

/-- spec 062 FR1: "The members simply appear one after another in the file" (RFC 1952 §2.2). -/
theorem gzip_files :
    let member : ByteArray := ⟨#[0x1F, 0x8B, 0x08, 0, 0, 0, 0, 0, 0, 0xFF, 0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00, 0x82, 0x89,
      0xD1, 0xF7, 5, 0, 0, 0]⟩
    Gzip.decodeFile (member ++ member) = ⟨hello ++ hello, 50, .done⟩ ∧
    Gzip.decode (member ++ member) = ⟨hello, 25, .done⟩ ∧
    (Gzip.decodeFile (member ++ hello)).ended = .error .identification ∧
    -- The limit is reached in the second member, where one alone reaches a limit of 2 bytes.
    Gzip.decodeFile (member ++ member) { output := some 7 } = ⟨hello ++ ⟨#[0x48, 0x65]⟩, 25 + 14, .limit .output⟩ ∧
    Gzip.decode member { output := some 2 } = ⟨⟨#[0x48, 0x65]⟩, 14, .limit .output⟩ := by
  decide +kernel

end Compression.Deflate.Test
