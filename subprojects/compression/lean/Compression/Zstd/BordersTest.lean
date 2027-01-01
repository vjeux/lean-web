import Compression.Writer
import Compression.Zstd.Compress
import Compression.Zstd.Test

/-!
# The borders of what RFC 8878 lets be

Each number that the text has for a least or a most is here with what is just inside and just outside, and each choice with all of its sides. What the reference decoder does where the text says nothing is in
`Compression.Zstd.LooseTest`.
-/

namespace Compression.Zstd.BordersTest

open Compression.Zstd.Test (frame block compressed ending copy formatted)

deriving instance DecidableEq for Except

/-- What a result has for an error; nothing when it is none. -/
def errorOf {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- Bytes. -/
def bytes (all : List UInt8) : ByteArray := all.toByteArray

/-! ## Numbers that are read from the end (§4.1) -/

/-- spec 062 FR11: bits before a position, "simply read in the reverse order from which they were written" (RFC 8878 §4.1): inside of a byte, over the border of two and of three, and up to the first bit of the stream; there are no more than that. Where a code can be shorter than what is looked at, zeros stand before the
first bit. -/
theorem bits_before_a_position :
    let stream := bytes [0xB4, 0x5A, 0x01]
    [(3, 3), (8, 8), (12, 8), (16, 16), (17, 1), (17, 17), (5, 0)].map (fun (pos, n) => takeBefore stream pos n) =
      [some (4, 0), some (0xB4, 0), some (0xAB, 4), some (0x5AB4, 0), some (1, 16), some (0x15AB4, 0), some (0, 5)] ∧
    takeBefore stream 3 4 = none ∧ [(3, 3), (3, 4), (3, 5), (0, 2)].map (fun (pos, n) => bitsBefore stream pos n) = [4, 8, 16, 0] ∧
    [[], [0], [1], [0x80], [0xFF, 0x01], [0xFF, 0x00]].map (fun all => lastBit? (bytes all)) = [none, none, some 0, some 7, some 8, none] := by
  decide +kernel

/-! ## Tables (§4.1.1) -/

/-- spec 062 FR11, FR7: descriptions with the smallest scale, whose 32 points go to the symbols in order, each value with the bits that what is left needs: of up to 33 those below 30 have five, and 30 and more six. "less than 1" counts as one; a zero has a flag behind it, and three of them another one. And what is no description: one
with more symbols than are expected, one that ends before its points do, and one with a larger scale than is allowed. -/
theorem descriptions_of_tables :
    let read (fields : List (Nat × Nat)) (symbols : Nat := 9) (mostLog : Nat := 5) : Option (List Int × Nat) :=
      match readDistribution mostLog symbols 1 (Compression.Test.stream fields) 0 with | .ok d pos => some (d.points.toList, pos) | _ => none
    -- 28 points, 2, "less than 1", and the last one.
    read [(0, 4), (29, 5), (3, 3), (0, 1), (0, 1)] = some ([28, 2, -1, -1], 16) ∧
    read [(0, 4), (1, 5), (0, 2), (63, 6)] = some ([0, 32], 24) ∧ read [(0, 4), (1, 5), (3, 2), (1, 2), (63, 6)] = some ([0, 0, 0, 0, 0, 32], 24) ∧
    read [(0, 4), (1, 5), (3, 2), (1, 2), (63, 6)] 6 = some ([0, 0, 0, 0, 0, 32], 24) ∧ read [(0, 4), (1, 5), (3, 2), (1, 2), (63, 6)] 5 = none ∧
    -- One point for the first symbol, and no other symbol that could have the 31 others.
    read [(0, 4), (2, 5), (0, 7)] 1 = none ∧ read [(0, 4), (2, 5), (63, 6)] 2 = some ([1, 31], 16) ∧
    read [(0, 4), (1, 5)] = none ∧ read [(1, 4), (1, 6), (0, 2), (127, 7)] = none ∧ read [(1, 4), (1, 6), (0, 2), (127, 7)] 9 6 = some ([0, 64], 24) := by
  decide +kernel

/-- spec 062 FR11: the table of RLE_Mode has one state, which takes no bits and leads to itself: "This symbol will be used for all sequences" (RFC 8878 §3.1.1.3.2.1). And one of 32 points, in which a "less than 1" probability takes the last cell, which reads all five bits. -/
theorem tables_and_their_states :
    Table.always 7 = { log := 0, cells := #[{ symbol := 7, bits := 0, base := 0 }] } ∧
    (let t := Table.of { log := 5, points := #[-1, 31] }
     (t.log, t.cells.size, t.cells[31]!, t.cells[0]!, t.cells[30]!) = (5, 32, { symbol := 0, bits := 5, base := 0 }, { symbol := 1, bits := 1, base := 30 }, { symbol := 1, bits := 0, base := 29 })) := by
  decide +kernel

/-! ## Headers of sequences (§3.1.1.3.2.1) -/

/-- spec 062 FR11, FR7: Number_of_Sequences in one, two and three bytes, each with its first and its last number, and each without its last byte; from a place in a block on. -/
theorem counts_of_sequences :
    let read (all : List UInt8) := (readCount (bytes (9 :: all)) 1).toOption
    [[0], [127], [128, 0], [254, 255], [255, 0, 0], [255, 255, 255]].map read = [some (0, 2), some (127, 2), some (0, 3), some (126 * 256 + 255, 3), some (0x7F00, 4), some (65535 + 0x7F00, 4)] ∧
    [[], [128], [254], [255], [255, 1]].map read = [none, none, none, none, none] ∧ read [1, 128, 255] = some (1, 2) ∧ read [255, 2, 3] = some (2 + 3 * 256 + 0x7F00, 4) := by
  decide +kernel

/-- spec 062 FR11: the offsets that a sequence can repeat (RFC 8878 §3.1.1.5): the first three values with literals before the copy, and without, where they are shifted by one and 3 is the last one less a byte; and what is above them. The first ones are 1, 4 and 8. -/
theorem offsets_that_repeat :
    let r : Recent := ⟨10, 20, 30⟩
    [1, 2, 3, 4, 5].map (r.resolve · 1) = [(10, ⟨10, 20, 30⟩), (20, ⟨20, 10, 30⟩), (30, ⟨30, 10, 20⟩), (1, ⟨1, 10, 20⟩), (2, ⟨2, 10, 20⟩)] ∧
    [1, 2, 3, 4].map (r.resolve · 0) = [(20, ⟨20, 10, 30⟩), (30, ⟨30, 10, 20⟩), (9, ⟨9, 10, 20⟩), (1, ⟨1, 10, 20⟩)] ∧ Recent.start = ⟨1, 4, 8⟩ := by
  decide +kernel

/-! ## Literals (§3.1.1.3.1, §4.2) -/

/-- The tree of the standard's example: 1, 01, 001, 0000 and 0001 for the values 0, 1, 2, 4 and 5. -/
def tree : Huffman := ((Huffman.of 11 #[4, 3, 2, 0, 1]).toOption).getD { depth := 0, cells := #[] }

/-- spec 062 FR11: the tree by its cells: as many as there are numbers of its depth, 4; each with the symbol whose code it begins with, and the length of that; and it is one of single symbols at first. Weights that are all zero but one have codes of one bit; and weights whose sum needs more than one further symbol are none. -/
theorem trees_by_their_cells :
    tree.depth = 4 ∧ tree.isDouble = false ∧ tree.cells = #[(4, 4), (5, 4), (2, 3), (2, 3), (1, 2), (1, 2), (1, 2), (1, 2), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)] ∧
    (Huffman.of 11 #[1]).toOption = some { depth := 1, cells := #[(0, 1), (1, 1)] } ∧ errorOf (Huffman.of 11 #[3, 1]) = some .weights ∧ errorOf (Huffman.of 11 #[]) = some .weights ∧ errorOf (Huffman.of 11 #[2]) = some .weights := by
  decide +kernel

/-- spec 062 FR11, FR7: descriptions of trees (RFC 8878 §4.2.1): "headerByte >= 128" has headerByte - 127 weights of four bits, and the last byte is whole when their number is odd; below it is the number of bytes of a series in FSE. Weights above 12 can't be of any code, for 11 bits are the most. And a description ends in its section. -/
theorem descriptions_of_trees :
    let read (all : List UInt8) := (treeDescription .standard (bytes all)).toOption.map fun (tree, used) => (tree.depth, used)
    read [0x84, 0x43, 0x20, 0x10] = some (4, 4) ∧ read [0x84, 0x43, 0x20, 0x10, 9, 9] = some (4, 4) ∧ read [0x80, 0x10] = some (1, 2) ∧
    [[], [0x80], [0x84, 0x43, 0x20], [3, 0, 0], [1]].map read = [none, none, none, none, none] ∧
    errorOf (treeDescription .standard .empty) = some .literalsEnd ∧ errorOf (treeDescription .standard (bytes [0x84, 0x43, 0x20])) = some .literalsEnd ∧ errorOf (treeDescription .standard (bytes [0x80, 0xD0])) = some .weights := by
  decide +kernel

/-- spec 062 FR11, FR7: weights in FSE whose table has too many symbols: of up to 256 each is read, and then it is said that they are too many; one that ends with 255 is an end too early. And a tree of 13 bits is none for the reference decoder, whose codes have 12 at most. -/
theorem weights_of_too_many_symbols :
    -- The accuracy log 6, a zero with its flags for so many, and nothing behind.
    let of (flags : List (Nat × Nat)) := errorOf (compressedWeights .standard (Compression.Test.stream ([(1, 4), (1, 6)] ++ flags)))
    of (List.replicate 85 (3, 2)) = some .distribution ∧ of (List.replicate 84 (3, 2) ++ [(2, 2)]) = some .tableEnd ∧
    errorOf (treeDescription .reference (bytes [0x8D, 0xCC, 0xCB, 0xA9, 0x87, 0x65, 0x43, 0x21])) = some .treeDepth := by
  decide +kernel

/-! ## Sections of a block (§3.1.1.3) -/

/-- What a literals section has: its bytes, and how many of the block it uses; or why it is none. -/
def literals (rules : Rules) (most : Nat) (room : Option Nat) (before : Option Huffman) (all : List UInt8) : Except Error (List UInt8 × Nat) :=
  (literalsSection rules most room before (bytes all)).map fun own => (own.bytes.toList, own.used)

/-- spec 062 FR11, FR7: a Raw_Literals_Block and an RLE_Literals_Block (RFC 8878 §3.1.1.3.1): as many literals as the block may have and one more, as many as the frame still has room for and one more, and a block that has just what the section says. An RLE_Literals_Block without the byte that it repeats is none. -/
theorem plain_literals_at_their_borders :
    let of (most : Nat) (room : Option Nat) (all : List UInt8) := literals .standard most room none all
    -- The size stands in the five bits above the type and the bit for the format, and with the other bit in twelve bits.
    [of 2 none [0x10, 7, 8], of 2 (some 2) [0x10, 7, 8], of 2 none [0x00, 0x00], of 9 none [0x04, 0x00], of 2 none [0x11, 7]] = [.ok ([7, 8], 3), .ok ([7, 8], 3), .ok ([], 1), .ok ([], 2), .ok ([7, 7], 2)] ∧
    [of 1 none [0x10, 7, 8], of 2 (some 1) [0x10, 7, 8], of 2 none [0x10, 7], of 2 none [0x10], of 2 (some 1) [0x11, 7], of 9 none [0x15, 0x00]] =
      [.error .literalsSize, .error .contentSize, .error .literalsEnd, .error .literalsEnd, .error .contentSize, .error .literalsEnd] := by
  decide +kernel

/-- spec 062 FR11, FR7: a section with a Huffman tree (§3.1.1.3.1.1, §3.1.1.3.1.6): it has a header of three bytes and something behind that, or there is none; with a tree and no stream it is none either. -/
theorem compressed_literals_at_their_borders :
    let two : Huffman := { depth := 1, cells := #[(0, 1), (1, 1)] }
    let of (most : Nat) (room : Option Nat) (tree : Option Huffman) (all : List UInt8) := literals .standard most room tree all
    -- One stream: two literals by a tree of two codes with one bit each, in two bytes for the tree and one for the stream: 0 and 1 below the bit that ends it.
    [of 2 none none [0x22, 0xC0, 0x00, 0x80, 0x10, 0x05], of 2 (some 2) none [0x22, 0xC0, 0x00, 0x80, 0x10, 0x05], of 2 none (some two) [0x23, 0x40, 0x00, 0x05, 0x00]] = [.ok ([0, 1], 6), .ok ([0, 1], 6), .ok ([0, 1], 4)] ∧
    [of 2 (some 1) none [0x22, 0xC0, 0x00, 0x80, 0x10, 0x05], of 1 none none [0x22, 0xC0, 0x00, 0x80, 0x10, 0x05], of 2 none none [0x23, 0x40, 0x00, 0x05, 0x00]] = [.error .contentSize, .error .literalsSize, .error .noTree] ∧
    -- Six literals in four streams, which are as few as there may be: two in each of the first three, and none in the last one.
    of 6 none (some two) [0x67, 0x80, 0x02, 1, 0, 1, 0, 1, 0, 0x05, 0x06, 0x07, 0x01, 0] = .ok ([0, 1, 1, 0, 1, 1], 13) ∧ of 6 none (some two) [0x57, 0x80, 0x02, 1, 0, 1, 0, 1, 0, 0x05, 0x06, 0x07, 0x01, 0] = .error .fewLiterals ∧
    -- A section that says three bytes for its stream, where two are left.
    of 2 none (some two) [0x23, 0xC0, 0x00, 0x00, 0x05] = .error .literalsEnd ∧
    [of 2 none none [0x22, 0x80, 0x00, 0x80, 0x10], of 2 none none [0x22, 0x40, 0x00, 0x80, 0x10], of 2 none none [0x22, 0x40, 0x00, 0x80], of 2 none none [0x22, 0x00, 0x00, 0x80], of 2 none (some two) [0x23, 0x40, 0x00, 0x05]].all
      (errorOf · = some .literalsEnd) := by
  decide +kernel

/-- spec 062 FR13: only four streams get a table of pairs in the reference decoder (`HUF_decompress1X1_DCtx_wksp`), though 769 literals in 99 bytes would get one: the literal 1, whose code is one bit, 769 times. -/
def one_stream_has_single_symbols : Bool :=
  let stream := pack (List.replicate 769 true ++ [true])
  -- Size_Format 00, 769 literals in 99 bytes, of which two are the tree's.
  let header := 2 + 769 * 16 + (stream.size + 2) * 2 ^ 14
  let block := bytes [header.toUInt8, (header / 256).toUInt8, (header / 65536).toUInt8, 0x80, 0x10] ++ stream ++ bytes [0]
  (literalsSection .reference 1024 none none block).toOption.any fun own => own.bytes == ⟨Array.replicate 769 1⟩ && own.tree.any (!·.isDouble) && takesPairs 769 99

#guard one_stream_has_single_symbols

/-- spec 062 FR11, FR7: a block that decodes to as much as it may, and to one byte more, each by its literals alone, by its sequences, and by what is left behind them (§3.1.1.3, §3.1.1.2.4). -/
theorem blocks_end_where_they_may :
    let of (most : Nat) (room : Option Nat) (block : List UInt8) : Except Error (List UInt8) :=
      (decodeBlock { rules := .standard, window := 1024, most, literals := 1024, room, known := .empty, out := .empty, start := 0 } {} (bytes block)).map (·.1.toList)
    -- A copy without a literal of what is two bytes before the block, behind which the literal is left.
    (decodeBlock { rules := .standard, window := 1024, most := 9, literals := 1024, room := none, known := .empty, out := bytes [7, 8], start := 0 } {} (bytes [0x08, 0x61, 0x01, 0x54, 0, 2, 0, 0x05])).map (·.1.toList) = .ok [7, 8, 7, 0x61] ∧
    -- "ab" without a sequence; and "a" with a copy of three bytes from one before, behind which "b" is left.
    of 2 none [0x10, 0x61, 0x62, 0x00] = .ok [0x61, 0x62] ∧ of 1 none [0x10, 0x61, 0x62, 0x00] = .error .blockSize ∧ of 2 (some 2) [0x10, 0x61, 0x62, 0x00] = .ok [0x61, 0x62] ∧
    of 4 none (copy 1) = .ok [0x61, 0x61, 0x61, 0x61] ∧ of 3 none (copy 1) = .error .blockSize ∧ of 4 (some 4) (copy 1) = .ok [0x61, 0x61, 0x61, 0x61] ∧ of 4 (some 3) (copy 1) = .error .contentSize ∧
    (let left : List UInt8 := [0x10, 0x61, 0x62, 0x01, 0x54, 1, 2, 0, 0x04]
     of 5 (some 5) left = .ok [0x61, 0x61, 0x61, 0x61, 0x62] ∧ of 5 (some 4) left = .error .contentSize ∧ of 4 (some 9) left = .error .blockSize) := by
  decide +kernel

/-- spec 062 FR11, FR7: a sequence by itself that makes as much as the block and the frame have room for, and one byte more: that is seen where it is, and not only at the end of the block. -/
theorem sequences_end_where_they_may :
    let of (most : Nat) (room : Option Nat) := (execute { rules := .standard, window := 1024, most, literals := 1024, room, known := .empty, out := .empty, start := 0 } (bytes [0x61]) 1 3 1 0 .empty).map (·.2.toList)
    [of 4 none, of 4 (some 4), of 3 none, of 4 (some 3), of 3 (some 3)] = [.ok [0x61, 0x61, 0x61, 0x61], .ok [0x61, 0x61, 0x61, 0x61], .error .blockSize, .error .contentSize, .error .contentSize] := by
  decide +kernel

/-- spec 062 FR11, FR7: four streams (§3.1.1.3.1.6): the jump table says where each begins, and there is one byte at least for each and for the last one what is left. With seven literals the first three have two each, and the last one. By the rules of the reference decoder's loops it is the same. -/
theorem four_streams_and_their_jump_table :
    let two : Huffman := { depth := 1, cells := #[(0, 1), (1, 1)] }
    let of (rules : Rules) (count : Nat) (streams : List UInt8) := (readStreams rules two (bytes streams) false count).map (·.toList)
    -- Each byte has a bit that ends it and below that a bit for each literal: 0 and 1, 1 and 0, 1 and 1, and 0.
    of .standard 7 [1, 0, 1, 0, 1, 0, 0x05, 0x06, 0x07, 0x02] = .ok [0, 1, 1, 0, 1, 1, 0] ∧ of .reference 7 [1, 0, 1, 0, 1, 0, 0x05, 0x06, 0x07, 0x02] = .ok [0, 1, 1, 0, 1, 1, 0] ∧
    of .standard 7 [1, 0, 1, 0, 1, 0, 0x05, 0x06, 0x07] = .error .literalsEnd ∧ of .standard 7 [1, 0, 1, 0, 2, 0, 0x05, 0x06, 0x07, 0x02] = .error .literalsStream ∧ of .standard 7 [1, 0, 1, 0, 3, 0, 0x05, 0x06, 0x07, 0x02] = .error .jumpTable ∧
    of .standard 7 [1, 1, 1, 0, 1, 0, 0x05, 0x06, 0x07, 0x02] = .error .jumpTable ∧ of .standard 7 [1, 0, 1, 1, 1, 0, 0x05, 0x06, 0x07, 0x02] = .error .jumpTable ∧ of .standard 7 [1, 0, 1, 0, 1, 1, 0x05, 0x06, 0x07, 0x02] = .error .jumpTable := by
  decide +kernel

/-- spec 062 FR11, FR7: the header of the sequences (§3.1.1.3.2): behind a number there is a byte for the modes, or there is none; behind no sequences there is nothing, in one byte or in two. -/
theorem headers_of_sequences_at_their_borders :
    let of (all : List UInt8) := (readSequencesHeader .standard (bytes all) 0 none).map (·.map fun h => (h.count, h.start))
    of [1] = .error .sequencesEnd ∧ of [1, 0] = .ok (some (1, 2)) ∧ of [0] = .ok none ∧ of [0, 0] = .error .extraData ∧ of [128, 0] = .ok none ∧ of [128, 0, 0] = .error .extraData ∧ of [128, 1] = .error .sequencesEnd ∧ of [1, 3] = .error .reservedModes := by
  decide +kernel

/-- spec 062 FR11, FR7: Block_Maximum_Size holds each kind of block (§3.1.1.2.3, §3.1.1.2.4), as many bytes as the window has and one more: by its own bytes, by the byte that it repeats, and by the size that it says for what is compressed. An empty block of any frame is one, and a byte that is repeated no time. -/
def blocks_of_the_largest_size : Bool :=
  -- An empty last block of a second frame: how much content that frame has is counted from its own beginning, also where the first one has more.
  (let d := decodeFrames ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x20, 3] ++ block 0 3 [1, 2, 3] ++ [0x28, 0xB5, 0x2F, 0xFD, 0x20, 2] ++ block 0 2 [4, 5] false ++ block 0 0 []).toArray⟩
   d.ended == .done && d.output == bytes [1, 2, 3, 4, 5]) &&
  (decodeFrames ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x20, 3] ++ block 0 3 [1, 2, 3] ++ [0x28, 0xB5, 0x2F, 0xFD, 0x20, 1] ++ block 0 0 []).toArray⟩).ended == .error .contentSize &&
  (decodeFrames ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x20, 3] ++ block 0 3 [1, 2, 3] ++ [0x28, 0xB5, 0x2F, 0xFD, 0x20, 0] ++ block 0 0 []).toArray⟩).ended == .done &&
  (decodeFrames ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x20, 3] ++ block 0 3 [1, 2, 3] ++ [0x28, 0xB5, 0x2F, 0xFD, 0x20, 4] ++ block 1 4 [9]).toArray⟩).output == bytes [1, 2, 3, 9, 9, 9, 9] &&
  -- Frame_Content_Size says a window of 4 bytes in a frame with one segment.
  let of (size : UInt8) (blocks : List UInt8) (rules : Rules := .standard) := let d := decode ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x20, size] ++ blocks).toArray⟩ {} rules; (d.ended, d.output.toList)
  of 4 (block 0 4 [1, 2, 3, 4]) == (.done, [1, 2, 3, 4]) && of 4 (block 0 5 [1, 2, 3, 4, 5]) == (.error .blockSize, []) && of 4 (block 1 4 [9]) == (.done, [9, 9, 9, 9]) && of 4 (block 1 5 [9]) == (.error .blockSize, []) &&
  of 4 (block 1 0 [9] false ++ block 0 4 [1, 2, 3, 4]) == (.done, [1, 2, 3, 4]) && of 4 (block 0 2 [1, 2] false ++ block 1 2 [9]) == (.done, [1, 2, 9, 9]) && of 0 (block 0 2 [1, 2]) .atOnceBefore16 == (.error .contentSize, []) && of 0 (block 0 0 []) == (.done, []) && of 0 (block 1 0 [9]) == (.error .blockSize, []) && of 0 (block 1 0 [9]) .atOnce == (.done, []) && of 0 (block 1 1 [9]) .atOnce == (.error .blockSize, []) &&
  of 4 (compressed (copy 1).dropLast) == (.error .blockSize, []) && of 4 (compressed [0x10, 0x61, 0x62, 0x00]) == (.error .contentSize, []) && of 3 (compressed [0x18, 0x61, 0x62, 0x00]) == (.error .blockSize, []) &&
  -- An empty last block says how much content there is, and by the rules from before 1.6 it does not.
  of 4 (block 0 0 []) == (.error .contentSize, []) && of 4 (block 0 0 []) .reference == (.error .contentSize, []) && of 4 (block 0 0 []) .before16 == (.done, []) && of 4 (block 0 0 [] false ++ block 0 3 [1, 2, 3]) .before16 == (.error .contentSize, [1, 2])

#guard blocks_of_the_largest_size

/-- spec 062 FR11, FR8: each byte of Content_Checksum is looked at, the lower half of XXH64 with its lowest byte first (§3.1.1), and of a second frame it is about that one's content. -/
def checksums_of_frames : Bool :=
  let check : List UInt8 := [0x32, 0xBF, 0x84, 0xBF]
  let of (check : List UInt8) := (decode (⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x04, 0x00]⟩ ++ (compressed (copy 1) ++ check).toByteArray)).ended
  of check == .done && (List.range 4).all (fun i => of (check.set i (check[i]! + 1)) == .error .checksum) &&
  let one : ByteArray := ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x04, 0x00]⟩ ++ (compressed (copy 1) ++ check).toByteArray
  -- The lower half of XXH64 of "aaaa" is 0xBF84BF32. A content whose half has a low 33rd bit and one with a high one are both right.
  (List.range 8).all (fun n =>
    let content := List.replicate n 0x61
    let sum := (XxHash.digest64 (bytes content)).toNat % 2 ^ 32
    (decode (⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x04, 0x00]⟩ ++ (block 0 n content ++ (List.range 4).map fun i => (sum / 256 ^ i).toUInt8).toByteArray)).ended == .done) &&
  (decodeFrames (frame (block 0 3 [1, 2, 3]) ++ one)).ended == .done && (decodeFrames (one ++ one)).output == ⟨Array.replicate 8 0x61⟩

#guard checksums_of_frames

/-- spec 062 FR11, FR7: a series of weights (§4.2.1.2) may have 255 of them and no more: here by a table of one symbol that takes no bits, with two states that come to an end only when there is no room for another weight. A table with two symbols gives each state's symbol in turn, and the last two behind the last bit. -/
theorem series_of_weights :
    let even : Table := { log := 1, cells := #[{ symbol := 1, bits := 1, base := 0 }, { symbol := 2, bits := 1, base := 0 }] }
    readTurns even (bytes [0x01]) 9 0 0 1 #[] = some #[1, 2] ∧ readTurns even (bytes [0x03]) 9 1 0 1 #[] = some #[1, 2, 2] ∧ readTurns even (bytes [0x02]) 9 1 0 1 #[] = some #[1, 2, 1] ∧
    readTurns even (bytes [0x02]) 2 1 0 1 #[] = none ∧ readTurns even (bytes [0x02]) 3 1 0 1 #[] = some #[1, 2, 1] ∧ readTurns (Table.always 0) (bytes [0x01]) 255 0 0 0 #[] = none := by
  decide +kernel

/-- spec 062 FR3, FR11: what a compressor writes has a use for each of its tables (§3.1.1.3.2.1): with two sequences whose codes differ an FSE table is right, and with two that are the same it is none, whatever that code is; in RLE_Mode it is not asked. A block without sequences has no table, and what is no block is for the decoder to refuse. -/
def tables_with_a_use : Bool :=
  -- A literal and a copy of three bytes from the offset 1 back, twice. The codes of the offsets have a table of 32 states, in which 0 has 31 and 2 has one, and the others are in RLE_Mode: 1 for the literals' lengths, and 0 for those of the copies.
  let c : Context := { rules := .reference, window := 1024, most := 1024, literals := 1024, room := none, known := .empty, out := .empty, start := 0 }
  let table := (Compression.Test.stream [(0, 4), (62, 6), (1, 2), (0, 2), (2, 2)]).toList
  let t := Table.of { log := 5, points := #[31, 0, -1] }
  let two := (List.range 32).find? fun i => t.cells[i]!.symbol = 2
  let none_ := (List.range 32).find? fun i => t.cells[i]!.symbol = 0 && t.cells[i]!.bits = 1
  -- The states stand behind the last bit, the first one on top, and the bits of each sequence below.
  let section_ (streams : List (Nat × Nat)) : List UInt8 := [0x10, 0x61, 0x62, 2, 0x64, 1] ++ table ++ [0] ++ (Compression.Test.stream (streams ++ [(1, 1)])).toList
  let needed (block : List UInt8) := tablesAreNeeded c {} (bytes block)
  two.any (fun two => none_.any fun none_ =>
    let z := t.cells[none_]!; let w := t.cells[two]!
    -- From the state of 0 to one of 0 and to that of 2; from that of 2 to one of 0 and to itself.
    (List.range 2).any (fun bit => t.cells[z.base + bit]!.symbol = 0 && !needed (section_ [(bit, z.bits), (none_, 5)])) &&
    (List.range 2).any (fun bit => t.cells[z.base + bit]!.symbol = 2 && needed (section_ [(bit, z.bits), (none_, 5)])) &&
    !needed (section_ [(1, 2), (two - w.base, w.bits), (1, 2), (two, 5)]) &&
    (List.range 32).all fun s => t.cells[s]!.symbol = 2 || needed (section_ [(s - w.base, w.bits), (1, 2), (two, 5)])) &&
  needed [0x10, 0x61, 0x62, 0] && needed [0x10, 0x61] && needed ([0x10, 0x61, 0x62, 2, 0x64, 1] ++ table ++ [0, 0]) && needed ([0x10, 0x61, 0x62, 2, 0x64, 1] ++ table ++ [0, 1]) && needed [] && needed (copy 1)

#guard tables_with_a_use

/-! ## Offsets and windows (§3.1.1.4, §5) -/

/-- spec 062 FR2, FR11, FR13: how far a sequence may copy from, by what is decoded, the window and the dictionary: from as many bytes as the window has, and no more; from just the beginning of the frame, and before it only what the dictionary has; and from there only until more than a window is decoded. -/
theorem copies_at_the_borders_of_the_window :
    let of (rules : Rules) (window decoded known offset : Nat) : Except Error (List UInt8) :=
      let out := (List.range decoded).map fun i => (65 + i).toUInt8
      (execute { rules, window, most := 99, literals := 99, room := none, known := bytes ((List.range known).map fun i => (97 + i).toUInt8), out := bytes out, start := 0 } .empty 0 3 offset 0 .empty).map (·.2.toList)
    of .standard 4 4 2 4 = .ok [65, 66, 67] ∧ of .standard 4 5 2 4 = .ok [66, 67, 68] ∧ of .standard 4 5 2 5 = .error .windowOffset ∧ of .standard 4 4 2 5 = .ok [98, 65, 66] ∧ of .standard 4 4 2 6 = .ok [97, 98, 65] ∧
    of .standard 4 4 2 7 = .error .offset ∧ of .standard 4 5 2 6 = .error .windowOffset ∧ of .standard 9 4 0 4 = .ok [65, 66, 67] ∧ of .standard 9 4 0 5 = .error .offset ∧ of .standard 9 4 0 0 = .error .offset ∧
    of .atOnce 4 5 2 5 = .ok [65, 66, 67] ∧ of .atOnce 4 5 2 6 = .ok [98, 65, 66] ∧
    -- Where only the dictionary is held to the window, and not the offsets, the beginning of the frame is in reach, and a byte before it is not.
    of { Rules.standard with holdsOffsets := false } 4 5 2 5 = .ok [65, 66, 67] ∧ of { Rules.standard with holdsOffsets := false } 4 5 2 6 = .error .windowOffset := by
  decide +kernel

/-! ## Frames (§3.1.1.1, §3.1.2) -/

/-- spec 062 FR7, FR11: a skippable frame without user data, and the same that ends a byte too early. -/
theorem skippable_frames_without_data :
    let frame := bytes [0x50, 0x2A, 0x4D, 0x18, 0, 0, 0, 0]
    skippableAt? frame 0 = some (⟨0, .empty⟩, 8) ∧ skippableAt? (frame.extract 0 7) 0 = none ∧ skippableAt? (bytes [0x5F, 0x2A, 0x4D, 0x18, 1, 0, 0, 0, 9]) 0 = some (⟨15, bytes [9]⟩, 9) ∧ skippableAt? (bytes [0x60, 0x2A, 0x4D, 0x18, 0, 0, 0, 0]) 0 = none := by
  decide +kernel

/-- spec 062 FR2, FR13: whether the content of a frame is held to its size before it ends: when there is no more room than for the content, just as much counts too. -/
theorem frames_that_are_held_to_their_room :
    let of (window size before : Nat) := ({ window, size := some size, dictionary := 0, hasChecksum := false } : Header).room before
    of 0 1088 0 = some 1088 ∧ of 0 1089 0 = none ∧ of 0 5 0 = some 5 ∧ of 0 5 9 = some 9 ∧ of 0 1089 1089 = some 1089 ∧ ({ window := 0, size := none, dictionary := 0, hasChecksum := false } : Header).room 9 = none := by
  decide +kernel

/-- spec 062 FR13: how much room the reference decoder makes for a frame: a window of 1,024 bytes at least, twice the largest block, and 64 bytes; or only what the frame has, when that is less. -/
theorem rooms_of_frames :
    let of (window : Nat) (size : Option Nat) := ({ window, size, dictionary := 0, hasChecksum := false } : Header).needs
    of 0 none = 1088 ∧ of 1023 none = 3134 ∧ of 1025 none = 3139 ∧ of 131073 none = 393281 ∧ of 0 (some 1087) = 1087 ∧ of 0 (some 1089) = 1088 := by
  decide +kernel

/-! ## Dictionaries (§5) -/

/-- spec 062 FR9, FR7: bytes that begin as a formatted dictionary does and end with its identifier are one without its tables, and so none; with a byte less they are raw content, which the text takes from eight bytes on. -/
theorem dictionaries_that_are_only_their_head :
    let head : List UInt8 := [0x37, 0xA4, 0x30, 0xEC, 1, 0, 0, 0]
    errorOf (Dictionary.of (bytes head)) = some .dictionaryFormat ∧ errorOf (Dictionary.of (bytes (head.take 7))) = some .dictionaryFormat ∧ ((Dictionary.of (bytes (head.take 7)) .reference).toOption.map (·.content.size)) = some 7 ∧
    errorOf (Dictionary.of (bytes head) .reference) = some .dictionaryFormat ∧ ((Dictionary.raw (bytes (List.replicate 8 7))).toOption.map (·.content.size)) = some 8 ∧ errorOf (Dictionary.raw (bytes (List.replicate 7 7))) = some .dictionaryFormat ∧
    ((Dictionary.of formatted).toOption.bind (·.entropy.tree)).map (·.isDouble) = some true := by
  decide +kernel

/-- spec 062 FR9, FR7: "Each repeat offset must have a value less than the dictionary size" (§5), and not 0: each of the three by itself, at the border and over it, and a dictionary that ends with them and has no content. -/
theorem offsets_of_a_dictionary :
    let of (first second third : UInt8) (content : Nat) := readRecent (bytes ([9, first, 0, 0, 0, second, 0, 0, 0, third, 0, 0, 0] ++ List.replicate content 7)) 1
    of 1 2 3 3 = .ok ⟨1, 2, 3⟩ ∧ of 3 2 1 3 = .ok ⟨3, 2, 1⟩ ∧ of 2 3 1 3 = .ok ⟨2, 3, 1⟩ ∧
    [of 4 2 1 3, of 1 4 1 3, of 1 2 4 3, of 0 2 1 3, of 1 0 1 3, of 1 2 0 3, of 1 1 1 0, readRecent (bytes [9, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]) 1].all (errorOf · = some .dictionaryFormat) := by
  decide +kernel

/-- spec 062 FR9, FR11: a dictionary's table of offsets has a symbol for each code up to the largest one, 31 for the reference decoder (§3.1.1.3.2.1.1), and a description with one symbol more is none: 30 zeros, and the one point that is missing for the symbol 31, or 32. -/
def codes_of_offsets_in_a_dictionary : Bool :=
  -- The accuracy log 5; 31 points for the symbol 0; a zero with its flags for so many; and the last point.
  let table (zeros : Nat) : ByteArray := Compression.Test.stream ([(0, 4), (62, 6), (1, 2)] ++ List.replicate ((zeros - 1) / 3) (3, 2) ++ [((zeros - 1) % 3, 2), (2, 2)])
  let dictionary (zeros : Nat) : ByteArray := formatted.extract 0 10 ++ table zeros ++ formatted.extract 12 formatted.size
  let of (zeros : Nat) (rules : Rules) := ((Dictionary.of (dictionary zeros) rules).toOption.bind fun d => d.entropy.tables).map fun t => t.offsets.cells[31]!.symbol
  -- The text has no largest code of its own, and a table has 256 symbols at most.
  of 30 .reference == some 31 && of 31 .reference == none && of 31 .standard == some 32 && of 254 .standard == some 255 && of 255 .standard == none

#guard codes_of_offsets_in_a_dictionary

/-! ## The ring of a frame that comes in pieces -/

/-- spec 062 FR13: the reference decoder's buffer has so much room, and begins again behind a piece when there is less left than the largest block, not when there is just as much; and not in a frame whose content fits. What lies behind its beginning is in reach, whole or, where it is held to the window once so much is decoded, as far as the window goes. -/
theorem buffers_begin_again :
    let wrote (room : Nat) (content : Option Nat) (most piece size : Nat) (h : History) := h.wrote room content most piece size
    wrote 100 none 10 128 90 {} = { own := 90 } ∧ wrote 100 none 10 128 91 {} = { own := 0, before := 91, isAgain := true } ∧ wrote 100 none 10 50 91 { own := 50 } = { own := 41, before := 100, isAgain := true } ∧
    wrote 100 (some 100) 10 128 91 {} = { own := 91 } ∧ wrote 100 (some 101) 10 128 91 {} = { own := 0, before := 91, isAgain := true } ∧ wrote 100 none 10 5 0 { own := 7 } = { own := 7 } ∧
    -- A byte at a time, which is the least.
    wrote 100 none 10 1 3 { own := 90 } = { own := 2, before := 91, isAgain := true } ∧ wrote 100 none 10 0 3 { own := 90 } = { own := 2, before := 91, isAgain := true } ∧
    (let h : History := { own := 30, before := 91, isAgain := true }
     h.reach true 50 50 = 20 ∧ h.reach true 50 49 = 91 ∧ h.reach false 50 99 = 91 ∧ h.reach true 200 250 = 91) ∧ ({} : History) = { own := 0, before := 0, isAgain := false } := by
  decide +kernel

/-- spec 062 FR13: a copy from behind the beginning of a buffer that began again: an offset up to what it has of its own since then, and one byte more, which is the last byte of what it had before. What it had at its first two places is overwritten by then, and a copy from there has the new bytes. -/
theorem copies_behind_the_beginning_of_the_buffer :
    let of (offset : Nat) : Except Error (List UInt8) :=
      (execute { rules := .reference, window := 99, most := 99, literals := 99, room := none, known := .empty, out := bytes [65, 66, 67, 68, 69, 70], start := 0, history := some ({ own := 2, before := 4, isAgain := true }, 4) } .empty 0 3 offset 0 .empty).map (·.2.toList)
    [of 1, of 2, of 3, of 6, of 7] = [.ok [70, 70, 70], .ok [69, 70, 69], .ok [68, 69, 70], .ok [69, 70, 67], .error .offset] ∧
    -- The same when the frame has two bytes more that the buffer has lost by then.
    [1, 2, 3, 6, 7].map (fun offset => (execute { rules := .reference, window := 99, most := 99, literals := 99, room := none, known := .empty, out := bytes [63, 64, 65, 66, 67, 68, 69, 70], start := 0, history := some ({ own := 2, before := 4, isAgain := true }, 4) } .empty 0 3 offset 0 .empty).map (·.2.toList)) =
      [of 1, of 2, of 3, of 6, of 7] := by
  decide +kernel

/-! ## What a compressor may write (§3.1.1.1.1.3, §3.1.1.3.2.1, §5) -/

/-- spec 062 FR3, FR14: the bit of a frame's header without a meaning is 0 in what a compressor writes, and a reserved identifier of a dictionary is none for frames that anybody gets; each with what is beside it. A skippable frame has no such bit. -/
theorem headers_that_compressors_write :
    let bits (all : List UInt8) := bytesBits (bytes all)
    isWritable .standard .none .start .empty (bits [0x28, 0xB5, 0x2F, 0xFD, 0x20, 0x10]) = true ∧ isWritable .standard .none .start .empty (bits [0x28, 0xB5, 0x2F, 0xFD, 0x30, 0x10]) = false ∧
    isWritable .standard .none .start .empty (bits [0x28, 0xB5, 0x2F, 0xFD, 0x20]) = true ∧ isWritable .standard .none .start .empty (bits [0x50, 0x2A, 0x4D, 0x18, 0x10]) = true ∧
    [32767, 32768, 2 ^ 31 - 1, 2 ^ 31].map isReservedId = [true, false, false, true] ∧
    [[0x01, 0x00, 7], [0x02, 0x00, 0xFF, 0x7F], [0x02, 0x00, 0x00, 0x80], [0x00, 0x00], [0x03, 0x00, 0, 0, 0, 0x80]].map (fun rest => isForThePublic (bytes ([0x28, 0xB5, 0x2F, 0xFD] ++ rest))) = [false, false, true, true, false] ∧ isForThePublic .empty = true ∧
    dictionaryIdOf? (bytes [0x28, 0xB5, 0x2F, 0xFD, 0x01, 0x00, 7]) = some 7 ∧ dictionaryIdOf? (bytes [0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00]) = some 0 ∧ dictionaryIdOf? (bytes [0x50, 0x2A, 0x4D, 0x18, 0, 0, 0, 0]) = none ∧ dictionaryIdOf? .empty = none := by
  decide +kernel

end Compression.Zstd.BordersTest
