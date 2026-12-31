import Compression.Zstd.Loose

/-!
# The literals of a block (RFC 8878 §3.1.1.3.1)

"All literals are regrouped in the first part of the block. They can be decoded first and then copied during Sequence Execution
(see Section 3.1.1.4), or they can be decoded on the flow during Sequence Execution. Literals can be stored uncompressed or
compressed using Huffman prefix codes. When compressed, an optional tree description can be present, followed by 1 or 4 streams"
(§3.1.1.3.1): here they are decoded first.
-/

namespace Compression.Zstd

/-- What a Literals_Section gives. -/
structure Literals where
  bytes : ByteArray
  /-- How many bytes of the block the section has. -/
  used : Nat
  /-- The Huffman tree for the Treeless_Literals_Blocks that follow. -/
  tree : Option Huffman

/-- The number in some bytes of a block. "For values spanning several bytes, the convention is little endian" (§3.1.1.3.1.1) -/
def little (block : ByteArray) (i count : Nat) : Nat := bytesFrom block i count

/-- "The Jump_Table is only present when there are 4 Huffman-coded streams. (Reminder: Huffman-compressed data consists of either
1 or 4 Huffman-coded streams.) If only 1 stream is present, it is a single bitstream occupying the entire remaining portion of the
literals block, encoded as described within Section 4.2.2. If there are 4 streams, Literals_Section_Header only provides enough
information to know the decompressed and compressed sizes of all 4 streams combined. The decompressed size of each stream is equal
to (Regenerated_Size+3)/4, except for the last stream, which may be up to 3 bytes smaller, to reach a total decompressed size as
specified in Regenerated_Size. The compressed size of each stream is provided explicitly in the Jump_Table" (§3.1.1.3.1.6). "The
Jump_Table is 6 bytes long and consists of three 2-byte little-endian fields, describing the compressed sizes of the first 3
streams. Stream4_Size is computed from Total_Streams_Size minus the sizes of other streams." "Each of these 4 bitstreams is then
decoded independently as a Huffman-coded stream, as described in Section 4.2.2" (§3.1.1.3.1.6) -/
def readFourStreams (tree : Huffman) (streams : ByteArray) (count : Nat) : Except Error ByteArray := do
  let table := Gen.Zstd.jumpTableBytes
  -- One byte at least for each stream.
  if streams.size < table + 4 then throw .literalsEnd
  let size1 := little streams 0 2
  let size2 := little streams 2 2
  let size3 := little streams 4 2
  if streams.size < table + size1 + size2 + size3 then throw .jumpTable
  let each := (count + 3) / 4
  let start2 := table + size1
  let start3 := start2 + size2
  let start4 := start3 + size3
  let out ← readStream tree (streams.extract table start2) each (.emptyWithCapacity count)
  let out ← readStream tree (streams.extract start2 start3) each out
  let out ← readStream tree (streams.extract start3 start4) each out
  readStream tree (streams.extract start4 streams.size) (count - 3 * each) out

/-- The literals of one stream or four; when they are not as the text says, those that the reference decoder takes from them, if the rules have that. -/
def readStreams (rules : Rules) (tree : Huffman) (streams : ByteArray) (isOne : Bool) (count : Nat) : Except Error ByteArray :=
  match if isOne then readStream tree streams count (.emptyWithCapacity count) else readFourStreams tree streams count, rules.looseLiterals with
  | .error .literalsStream, some isFast =>
    match if isOne then looseStream tree streams 0 streams.size count .empty
      else
        let table := Gen.Zstd.jumpTableBytes
        let sizes := [little streams 0 2, little streams 2 2, little streams 4 2]
        looseStreams isFast tree streams table (sizes ++ [streams.size - table - sizes.sum]) count with
    | some bytes => .ok bytes
    | none => .error .literalsStream
  | read, _ => read

/-- What the first byte says of the header. "The Size_Format is divided into two families: For Raw_Literals_Block and
RLE_Literals_Block, it's only necessary to decode Regenerated_Size. There is no Compressed_Size field. For Compressed_Block and
Treeless_Literals_Block, it's required to decode both Compressed_Size and Regenerated_Size (the decompressed size). It's also
necessary to decode the number of streams (1 or 4)" (§3.1.1.3.1.1), where "Compressed_Block" can only be a
Compressed_Literals_Block. "Size_Format for Raw_Literals_Block and RLE_Literals_Block uses 1 or 2 bits." "Only Stream_1 is present
for these cases. Note that it is permitted to represent a short value (for example, 13) using a long format, even if it's less
efficient. Size_Format for Compressed_Literals_Block and Treeless_Literals_Block always uses 2 bits." "Both the Compressed_Size
and Regenerated_Size fields follow little-endian convention" (§3.1.1.3.1.1). -/
def sizeFormat (type : Gen.Zstd.LiteralsBlockType) (first : Nat) : SizeFormat :=
  let format := Gen.Zstd.Size_Format.of first
  match type with
  | .raw_Literals_Block | .rle_Literals_Block => Gen.Zstd.plainFormats[format]!
  | .compressed_Literals_Block | .treeless_Literals_Block => Gen.Zstd.compressedFormats[format]!

/-- The Literals_Section at the beginning of a block. "This field describes how literals are packed" (§3.1.1.3.1.1) It is one of

* "Raw_Literals_Block: Literals are stored uncompressed. Literals_Section_Content is Regenerated_Size" (§3.1.1.3.1.1). "The data
  in Stream_1 is Regenerated_Size bytes long. It contains the raw literals data to be used during Sequence Execution (Section
  3.1.1.3.2)" (§3.1.1.3.1.2)
* "RLE_Literals_Block: Literals consist of a single-byte value repeated Regenerated_Size times. Literals_Section_Content is 1"
  (§3.1.1.3.1.1). "Stream_1 consists of a single byte that should be repeated Regenerated_Size times to generate the decoded
  literals" (§3.1.1.3.1.3)
* "Compressed_Literals_Block: This is a standard Huffman-compressed block, starting with a Huffman tree description. See details
  below. Literals_Section_Content is Compressed_Size."
* "Treeless_Literals_Block: This is a Huffman-compressed block, using the Huffman tree from the previous Compressed_Literals_Block
  or a dictionary if there is no previous Huffman-compressed literals block. Huffman_Tree_Description will be skipped. Note that
  if this mode is triggered without any previous Huffman table in the frame (or dictionary, per Section 5), it should be treated
  as data corruption. Literals_Section_Content is Compressed_Size" (§3.1.1.3.1.1)

"Both of these modes contain Huffman-coded data. For Treeless_Literals_Block, the Huffman table comes from the previously
compressed literals block, or from a dictionary; see Section 5" (§3.1.1.3.1.4): that is the last block with a tree of its own, by
erratum 8668 (`docs/spec-issues/zstandard-treeless-literals.md`) and as said above. "This section is only present when the
Literals_Block_Type type is Compressed_Literals_Block (2). The format of Huffman_Tree_Description can be found in Section 4.2.1.
The size of Huffman_Tree_Description is determined during the decoding process. It must be used to determine where streams begin."
"Total_Streams_Size = Compressed_Size - Huffman_Tree_Description_Size" (§3.1.1.3.1.5), as "Note that Compressed_Size includes the
size of the Huffman_Tree_Description when it is present" (§3.1.1.3.1.1).

`most` is Block_Maximum_Size, `room` how much the content of the frame may still have, and `tree` the one of the block before. -/
def literalsSection (rules : Rules) (most : Nat) (room : Option Nat) (tree : Option Huffman) (block : ByteArray) :
    Except Error Literals := do
  -- One byte for the header of each of the two sections.
  if block.size < 2 then throw .literalsEnd
  let type := Gen.Zstd.LiteralsBlockType.of (Gen.Zstd.Literals_Block_Type.of block[0]!.toNat)
  let format := sizeFormat type block[0]!.toNat
  match type with
  | .raw_Literals_Block | .rle_Literals_Block =>
    let isRaw := type = .raw_Literals_Block
    -- The header, and the byte that an RLE_Literals_Block repeats.
    if block.size < format.bytes + if isRaw then 0 else 1 then throw .literalsEnd
    let size := format.regenerated.of (little block 0 format.bytes)
    let used := format.bytes + if isRaw then size else 1
    if most < size then throw .literalsSize
    if room.any (· < size) then throw .contentSize
    if block.size < used then throw .literalsEnd
    if isRaw then return { bytes := block.extract format.bytes used, used, tree }
    return { bytes := ⟨Array.replicate size block[format.bytes]!⟩, used, tree }
  | .compressed_Literals_Block | .treeless_Literals_Block =>
    let isTreeless := type = .treeless_Literals_Block
    if isTreeless && !tree.isSome then throw .noTree
    -- Three bytes of header, one at least of the section, and one for the header of the other section.
    if block.size < 5 then throw .literalsEnd
    let header := little block 0 format.bytes
    let size := format.regenerated.of header
    let used := format.bytes + format.compressed.of header
    if most < size then throw .literalsSize
    if size < format.least then throw .fewLiterals
    if block.size < used then throw .literalsEnd
    if room.any (· < size) then throw .contentSize
    let own := block.extract format.bytes used
    let (tree, start) ← match (if isTreeless then tree else none) with
      | some tree => pure (tree, 0)
      | none =>
        let (tree, start) ← treeDescription rules own
        pure ({ tree with isDouble := format.streams ≠ 1 ∧ takesPairs size own.size }, start)
    let streams := own.extract start own.size
    if !isTreeless && streams.size = 0 then throw .literalsEnd
    let bytes ← readStreams rules tree streams (format.streams = 1) size
    return { bytes, used, tree := some tree }

end Compression.Zstd
