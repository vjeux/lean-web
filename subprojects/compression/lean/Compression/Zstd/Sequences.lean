import Compression.Format
import Compression.Gen.Zstd.Tables
import Compression.Zstd.Literals

/-!
# The sequences of a block (RFC 8878 §3.1.1.3.2 to §3.1.1.5)

"A compressed block is a succession of sequences. A sequence is a literal copy command, followed by a match copy command. A
literal copy command specifies a length. It is the number of bytes to be copied (or extracted) from the Literals_Section. A match
copy command specifies an offset and a length." "The Sequences_Section regroups all symbols required to decode commands. There are
three symbol types: literals length codes, offset codes, and match length codes. They are encoded together, interleaved, in a
single "bitstream"" (§3.1.1.3.2)
-/

namespace Compression.Zstd

/-! ## The header of the section (§3.1.1.3.2.1) -/

/-- The decoding tables of the three symbol types, which Repeat_Mode uses again. -/
structure Tables where
  literalsLengths : Table
  offsets : Table
  matchLengths : Table
deriving Repr, DecidableEq

/-- Predefined_Mode. "If Predefined_Mode is selected for a symbol type, its FSE decoding table is generated from a predefined
distribution table defined here" (§3.1.1.3.2.2) "If any sequence in the compressed block requires a larger offset than this, it's
not possible to use the default distribution to represent it" (§3.1.1.3.2.2.3): an offset code beyond the last one has no state.
-/
def predefined : Tables where
  literalsLengths := .of { log := Gen.Zstd.literalsLengthDefaultLog, points := Gen.Zstd.literalsLengthDefault.toArray }
  offsets := .of { log := Gen.Zstd.offsetDefaultLog, points := Gen.Zstd.offsetDefault.toArray }
  matchLengths := .of { log := Gen.Zstd.matchLengthDefaultLog, points := Gen.Zstd.matchLengthDefault.toArray }

/-- The table of a symbol type by its Compression_Mode, and the position after its description:

* "Predefined_Mode: A predefined FSE (see Section 4.1) distribution table is used, as defined in Section 3.1.1.3.2.2. No
  distribution table will be present."
* "RLE_Mode: The table description consists of a single byte, which contains the symbol's value. This symbol will be used for all
  sequences."
* "FSE_Compressed_Mode: Standard FSE compression. A distribution table will be present. The format of this distribution table is
  described in Section 4.1.1." "This mode must not be used when only one symbol is present; RLE_Mode should be used instead
  (although any other mode will work)": `Rules.symbols` has what a decoder makes of that.
* "Repeat_Mode: The table used in the previous Compressed_Block with Number_Of_Sequences > 0 will be used again, or if this is the
  first block, the table in the dictionary will be used. Note that this includes RLE_Mode, so if Repeat_Mode follows RLE_Mode, the
  same symbol will be repeated. It also includes Predefined_Mode, in which case Repeat_Mode will have the same outcome as
  Predefined_Mode. No distribution table will be present" (§3.1.1.3.2.1)

`symbols` is how many codes there are, and `mostLog` "the maximum allowed accuracy log". -/
def readTable (rules : Rules) (mode : Gen.Zstd.CompressionMode) (default : Table) (before : Option Table) (symbols mostLog : Nat)
    (block : ByteArray) (start : Nat) : Except Error (Table × Nat) :=
  match mode with
  | .predefined_Mode => .ok (default, start)
  | .rle_Mode =>
    if block.size ≤ start then .error .tableEnd
    else
      let symbol := block[start]!.toNat
      if symbols ≤ symbol then .error .symbol else .ok (.always symbol, start + 1)
  | .fse_Compressed_Mode => (describedTable rules mostLog symbols block start).map fun (distribution, stop) => (.of distribution, stop)
  | .repeat_Mode => match before with
    | some table => .ok (table, start)
    | none => .error .noTable

/-- Number_of_Sequences, and the position after it. "Number_of_Sequences is a variable size field using between 1 and 3 bytes. If
the first byte is "byte0"" (§3.1.1.3.2.1): then come the cases of `Gen.Zstd.shortCount` and `Gen.Zstd.longCount`. -/
def readCount (block : ByteArray) (start : Nat) : Except Error (Nat × Nat) :=
  let byte (i : Nat) := block[start + i]!.toNat
  if block.size < start + 1 then .error .sequencesEnd
  else if byte 0 < Gen.Zstd.shortCount then .ok (byte 0, start + 1)
  else if byte 0 < Gen.Zstd.longCount then
    if block.size < start + 2 then .error .sequencesEnd
    else .ok ((byte 0 - Gen.Zstd.shortCount) * 256 + byte 1, start + 2)
  else if block.size < start + 3 then .error .sequencesEnd
  else .ok (byte 1 + byte 2 * 256 + Gen.Zstd.longCountOffset, start + 3)

/-- What the section says before its bitstream. -/
structure SequencesHeader where
  /-- Number_of_Sequences. -/
  count : Nat
  tables : Tables
  /-- Where the bitstream begins. -/
  start : Nat

/-- Sequences_Section_Header and the tables after it, or nothing when there are no sequences. "The Sequences_Section starts by a
header, followed by optional probability tables for each symbol type, followed by the bitstream. Sequences_Section_Header
[Literals_Length_Table] [Offset_Table] [Match_Length_Table] bitStream" (§3.1.1.3.2) "if (byte0 == 0): there are no sequences. The
sequence section stops here. Decompressed content is defined entirely as Literals_Section content. The FSE tables used in
Repeat_Mode are not updated" (§3.1.1.3.2.1). The number 0 fits in two bytes too, and means the same there, by erratum 9267
(`docs/spec-issues/zstandard-no-sequences.md`). "Symbol_Compression_Modes is a single byte, defining the compression mode of each
symbol type." "Literals_Lengths_Mode, Offsets_Mode, and Match_Lengths_Mode define the Compression_Mode of literals length codes,
offset codes, and match length codes, respectively. They follow the same enumeration" (§3.1.1.3.2.1). -/
def readSequencesHeader (rules : Rules) (block : ByteArray) (start : Nat) (before : Option Tables) :
    Except Error (Option SequencesHeader) := do
  let (count, start) ← readCount block start
  if count = 0 then
    if start < block.size then throw .extraData else return none
  if block.size ≤ start then throw .sequencesEnd
  let modes := block[start]!.toNat
  if Gen.Zstd.Reserved.of modes ≠ 0 then throw .reservedModes
  let mode (field : Field) := Gen.Zstd.CompressionMode.of (field.of modes)
  let (literalsLengths, start) ← readTable rules (mode Gen.Zstd.Literal_Lengths_Mode) predefined.literalsLengths
    (before.map (·.literalsLengths)) Gen.Zstd.literalsLengthCodes.size Gen.Zstd.mostLengthLog block (start + 1)
  let (offsets, start) ← readTable rules (mode Gen.Zstd.Offsets_Mode) predefined.offsets (before.map (·.offsets))
    (rules.offsetCode + 1) Gen.Zstd.mostOffsetLog block start
  let (matchLengths, start) ← readTable rules (mode Gen.Zstd.Match_Lengths_Mode) predefined.matchLengths
    (before.map (·.matchLengths)) Gen.Zstd.matchLengthCodes.size Gen.Zstd.mostLengthLog block start
  return some { count, tables := { literalsLengths, offsets, matchLengths }, start }

/-! ## Offsets (§3.1.1.5) -/

/-- "As seen above, the first three values define a repeated offset; we will call them Repeated_Offset1, Repeated_Offset2, and
Repeated_Offset3. They are sorted in recency order, with Repeated_Offset1 meaning "most recent one"." "For the first block, the
starting offset history is populated with the following values: Repeated_Offset1 (1), Repeated_Offset2 (4), and Repeated_Offset3
(8), unless a dictionary is used, in which case they come from the dictionary. Then each block gets its starting offset history
from the ending values of the most recent Compressed_Block. Note that blocks that are not Compressed_Block are skipped; they do
not contribute to offset history" (§3.1.1.5). -/
structure Recent where
  first : Nat
  second : Nat
  third : Nat
deriving Repr, DecidableEq

/-- Those of the first block. -/
def Recent.start : Recent := match Gen.Zstd.firstOffsets with
  | [first, second, third] => { first, second, third }
  | _ => ⟨0, 0, 0⟩

/-- The offset that an Offset_Value stands for, and the Repeated_Offsets after it. "The offset to copy from is determined by
offset_value: if Offset_Value > 3, then the offset is Offset_Value - 3; if Offset_Value is from 1-3, the offset is a special
repeat offset value" (§3.1.1.4) "Offset_Value from 1 to 3 are special: they define "repeat codes"" (§3.1.1.3.2.1.1) "If
offset_value is 1, then the offset used is Repeated_Offset1, etc. There is one exception: when the current sequence's
literals_length is 0, repeated offsets are shifted by 1, so an offset_value of 1 means Repeated_Offset2, an offset_value of 2
means Repeated_Offset3, and an offset_value of 3 means Repeated_Offset1 - 1_byte" (§3.1.1.5).

"During the execution of the sequences of a Compressed_Block, the Repeated_Offsets' values are kept up to date, so that they
always represent the three most recently used offsets. In order to achieve that, they are updated after executing each sequence in
the following way: When the sequence's offset_value does not refer to one of the Repeated_Offsets -- when it has value greater
than 3, or when it has value 3 and the sequence's literals_length is zero -- the Repeated_Offsets' values are shifted back one,
and Repeated_Offset1 takes on the value of the offset that was just used. Otherwise, when the sequence's offset_value refers to
one of the Repeated_Offsets -- when it has value 1 or 2, or when it has value 3 and the sequence's literals_length is non-zero --
the Repeated_Offsets are reordered, so that Repeated_Offset1 takes on the value of the used Repeated_Offset, and the existing
values are pushed back from the first Repeated_Offset through to the Repeated_Offset selected by the offset_value. This
effectively performs a single-stepped wrapping rotation of the values of these offsets, so that their order again reflects the
recency of their use" (§3.1.1.5) -/
def Recent.resolve (r : Recent) (value literalsLength : Nat) : Nat × Recent :=
  if value > Gen.Zstd.repeatCodes then
    let offset := value - Gen.Zstd.repeatCodes
    (offset, ⟨offset, r.first, r.second⟩)
  else match (if literalsLength = 0 then value + 1 else value) with
    | 1 => (r.first, r)
    | 2 => (r.second, ⟨r.second, r.first, r.third⟩)
    | 3 => (r.third, ⟨r.third, r.first, r.second⟩)
    | _ => (r.first - 1, ⟨r.first - 1, r.first, r.second⟩)

/-! ## Execution (§3.1.1.4) -/

/-! What the reference decoder's buffer does, `History`, `Context.inBuffer` and `copyOver`, is after `ZSTD_decompressStream`, `ZSTD_checkContinuity` and `ZSTD_execSequence` of Zstandard, as Chromium has it:
<https://github.com/facebook/zstd/blob/10da6ba6de05e29169261fa4b68eb99239f770dd/lib/decompress/zstd_decompress.c> and
<https://github.com/facebook/zstd/blob/10da6ba6de05e29169261fa4b68eb99239f770dd/lib/decompress/zstd_decompress_block.c>. -/

/-- What the buffer of a frame that comes in pieces has of its content (`Rules.ring`): the content since the decoder began to fill it again from its beginning,
and what lies behind that from the time before. -/
structure History where
  own : Nat := 0
  before : Nat := 0
  /-- Whether it was filled again. -/
  isAgain : Bool := false
deriving Repr, DecidableEq

/-- The history after `size` more bytes, `piece` at a time, in a buffer of `room`, whose blocks have up to `most`: when the next one might not fit, and there is more
than the buffer has, it goes to the beginning (`zdss_flush` in `ZSTD_decompressStream`, `ZSTD_checkContinuity`). -/
def History.wrote (room : Nat) (content : Option Nat) (most piece size : Nat) (h : History) : History :=
  let rec go : (fuel left : Nat) → History → History
    | 0, _, h => h
    | fuel + 1, left, h =>
      if left = 0 then h
      else
        let own := h.own + min (max piece 1) left
        go fuel (left - max piece 1) (if content.all (room < ·) ∧ room < own + most then { own := 0, before := own, isAgain := true } else { h with own })
  go (size + 1) size h

/-- How much of what lies there from the time before a block may use, when `decoded` bytes of the frame are: all of it, or, where it is held to the window then,
what the window has of it. -/
def History.reach (h : History) (isHeld : Bool) (window decoded : Nat) : Nat := if isHeld ∧ window ≤ decoded then min h.before (window - h.own) else h.before

/-- What a block is decoded in. -/
structure Context where
  rules : Rules
  /-- Window_Size. -/
  window : Nat
  /-- What a block may decode to: Block_Maximum_Size, unless the rules hold that only to the largest block. -/
  most : Nat
  /-- Block_Maximum_Size, which its literals are held to. -/
  literals : Nat
  /-- How much the content of the frame may still have, when that is held to its size here. -/
  room : Option Nat
  /-- The content of the dictionary. -/
  known : ByteArray
  /-- All of the output, whose bytes from `start` on are the frame's. -/
  out : ByteArray
  start : Nat
  /-- What the buffer has, when the offsets are held to that, and how much of the time before is in reach. -/
  history : Option (History × Nat) := none

/-- How much of the frame is decoded before the block. -/
def Context.decoded (c : Context) : Nat := c.out.size - c.start

/-- The byte `i` of that. -/
def Context.earlier (c : Context) (i : Nat) : UInt8 := c.out[c.start + i]!

/-- `count` bytes of `from` from `i` on, after `to`. -/
def appendSlice (source : ByteArray) : (count i : Nat) → (to : ByteArray) → ByteArray
  | 0, _, to => to
  | count + 1, i, to => appendSlice source count (i + 1) (to.push source[i]!)

/-- The byte at the place `i` of the buffer, while the block has `content`: the content is there since it was filled again, and behind that what it had before. -/
def Context.inBuffer (c : Context) (h : History) (content : ByteArray) (i : Nat) : UInt8 :=
  if i < h.own then c.earlier (c.decoded - h.own + i)
  else if i - h.own < content.size then content[i - h.own]!
  else c.earlier (c.decoded - h.own - h.before + i)

/-- `length` more bytes after `content`, by an offset that leads `back` bytes behind the content that is there since the buffer was filled again: first from the
end of what it had before, and then from its beginning (`ZSTD_execSequence`). -/
def copyOver (c : Context) (h : History) (back length : Nat) (content : ByteArray) : ByteArray :=
  let first := (List.range (min back length)).foldl (init := content) fun to k => to.push (c.inBuffer h content (h.before - back + k))
  (List.range (length - back)).foldl (init := first) fun to i => to.push (c.inBuffer h to i)

/-- A sequence. "Once literals and sequences have been decoded, they are combined to produce the decoded content of a block. Each
sequence consists of a tuple of (literals_length, offset_value, match_length), decoded as described in the Sequences_Section
(Section 3.1.1.3.2). To execute a sequence, first copy literals_length bytes from the decoded literals to the output. Then,
match_length bytes are copied from previous decoded data." "The offset is defined as from the current position (after copying the
literals), so an offset of 6 and a match length of 3 means that 3 bytes should be copied from 6 bytes back. Note that all offsets
leading to previously decoded data must be smaller than Window_Size defined in Frame_Header_Descriptor (Section 3.1.1.1.1)"
(§3.1.1.4). One of Window_Size is right too, so that is corrected (`docs/spec-issues/zstandard-offsets-of-the-window.md`): "all offsets
leading to previously decoded data must … Window_Size defined in Frame_Header_Descriptor" is read with "not be larger than" in the middle.
`content` is what the block has so far, and `used` how many of its literals are in there.

"As long as the amount of data decoded from this frame is less than or equal to Window_Size, sequence commands may specify offsets
longer than the total length of decoded output so far to reference back to the dictionary, even parts of the dictionary with
offsets larger than Window_Size. After the total output has surpassed Window_Size, however, this is no longer allowed, and the
dictionary is no longer accessible" (§5): the dictionary is before the beginning of the frame. -/
def execute (c : Context) (literals : ByteArray) (literalsLength matchLength offset used : Nat) (content : ByteArray) :
    Except Error (Nat × ByteArray) :=
  let size := content.size + literalsLength + matchLength
  if c.room.any (· < size) then .error .contentSize
  else if c.most < size then .error .blockSize
  else if literals.size < used + literalsLength then .error .literalsUsed
  else
    let decoded := c.decoded + content.size + literalsLength
    if offset = 0 || decoded + c.known.size < offset then .error .offset
    else if let some (h, reach) := c.history then
      let content := appendSlice literals literalsLength used content
      let own := h.own + content.size
      if offset ≤ own ∨ ¬ h.isAgain then .ok (used + literalsLength, copyFrom c.known c.out c.start offset matchLength content)
      else if own + reach < offset then .error .offset
      else .ok (used + literalsLength, copyOver c h (offset - own) matchLength content)
    else if c.rules.holdsOffsets ∧ c.window < offset ∧ offset ≤ decoded then .error .windowOffset
    else if c.window < decoded ∧ decoded < offset ∧ ¬ c.rules.dictionaryByBlock then .error .windowOffset
    else
      let content := appendSlice literals literalsLength used content
      .ok (used + literalsLength, copyFrom c.known c.out c.start offset matchLength content)

/-! ## The bitstream (§3.1.1.3.2.1.2) -/

/-- The states of the three tables. "FSE decoding requires a 'state' to be carried from symbol to symbol." "For sequence decoding,
a separate state keeps track of each literals length, offset, and match length code" (§3.1.1.3.2.1.2) -/
structure States where
  literalsLength : Nat
  offset : Nat
  matchLength : Nat

/-- "The bitstream starts with initial FSE state values, each using the required number of bits in their respective accuracy,
decoded previously from their normalized distribution. It starts with Literals_Length_State, followed by Offset_State, and finally
Match_Length_State. Note that all values are read backward, so the 'start' of the bitstream is at the highest position in memory,
immediately before the last 1 bit for padding" (§3.1.1.3.2.1.2) "To obtain the initial state value, consume Accuracy_Log bits from
the stream as a little-endian value" (§4.1). -/
def readStates (t : Tables) (stream : ByteArray) (pos : Nat) : Option (States × Nat) := do
  let (literalsLength, pos) ← takeBefore stream pos t.literalsLengths.log
  let (offset, pos) ← takeBefore stream pos t.offsets.log
  let (matchLength, pos) ← takeBefore stream pos t.matchLengths.log
  return ({ literalsLength, offset, matchLength }, pos)

/-- "If it is not the last sequence in the block, the next operation is to update states. Using the rules precalculated in the
decoding tables, Literals_Length_State is updated, followed by Match_Length_State, and then Offset_State" (§3.1.1.3.2.1.2). -/
def updateStates (l o m : Cell) (stream : ByteArray) (pos : Nat) : Option (States × Nat) := do
  let (literalsLength, pos) ← takeBefore stream pos l.bits
  let (matchLength, pos) ← takeBefore stream pos m.bits
  let (offset, pos) ← takeBefore stream pos o.bits
  return ({ literalsLength := l.base + literalsLength, offset := o.base + offset, matchLength := m.base + matchLength }, pos)

/-- What the sequences leave. -/
structure Executed where
  content : ByteArray
  /-- How many of the literals are used. -/
  used : Nat
  recent : Recent

/-- `count` sequences. "After decoding the starting states, a single sequence is decoded Number_Of_Sequences times. These
sequences are decoded in order from first to last. Since the compressor writes the bitstream in the forward direction, this means
the compressor must encode the sequences starting with the last one and ending with the first. For each of the symbol types, the
FSE state can be used to determine the appropriate code. The code then defines the Baseline and Number_of_Bits to read for each
type." "Decoding starts by reading the Number_of_Bits required to decode offset. It does the same for Match_Length and then for
Literals_Length. This sequence is then used for Sequence Execution (see Section 3.1.1.4)." "This operation will be repeated
Number_of_Sequences times. At the end, the bitstream shall be entirely consumed; otherwise, the bitstream is considered corrupted"
(§3.1.1.3.2.1.2).

"Each symbol is a code in its own context, which specifies Baseline and Number_of_Bits to add. Codes are FSE compressed and
interleaved with raw additional bits in the same bitstream." "The literals length is equal to the decoded Baseline plus the result
of reading Number_of_Bits bits from the bitstream, as a little-endian value." "The match length is equal to the decoded Baseline
plus the result of reading Number_of_Bits bits from the bitstream, as a little-endian value." "An offset code is also the number
of additional bits to read in little-endian fashion and can be translated into an Offset_Value using the following formulas:"
"This means that maximum Offset_Value is (2^(N+1)) - 1, supporting back-reference distance up to (2^(N+1)) - 4, but it is limited
by the maximum back-reference distance (see Section 3.1.1.1.2)" (§3.1.1.3.2.1.1) -/
def runSequences (c : Context) (t : Tables) (literals stream : ByteArray) :
    (count pos : Nat) → States → Executed → Except Error Executed
  | 0, pos, _, e => if pos = 0 then .ok e else .error .sequencesStream
  | count + 1, pos, s, e =>
    let l := t.literalsLengths.cells[s.literalsLength]!
    let o := t.offsets.cells[s.offset]!
    let m := t.matchLengths.cells[s.matchLength]!
    let (literalsBase, literalsBits) := Gen.Zstd.literalsLengthCodes[l.symbol]!
    let (matchBase, matchBits) := Gen.Zstd.matchLengthCodes[m.symbol]!
    match takeBefore stream pos o.symbol with
    | none => .error .sequencesStream
    | some (offsetExtra, pos) => match takeBefore stream pos matchBits with
      | none => .error .sequencesStream
      | some (matchExtra, pos) => match takeBefore stream pos literalsBits with
        | none => .error .sequencesStream
        | some (literalsExtra, pos) =>
          let literalsLength := literalsBase + literalsExtra
          let (offset, recent) := e.recent.resolve (Gen.Zstd.Offset_Value o.symbol offsetExtra) literalsLength
          match execute c literals literalsLength (matchBase + matchExtra) offset e.used e.content with
          | .error why => .error why
          | .ok (used, content) =>
            if count = 0 then runSequences c t literals stream 0 pos s { content, used, recent }
            else match updateStates l o m stream pos with
              | none => .error .sequencesStream
              | some (s, pos) => runSequences c t literals stream count pos s { content, used, recent }

/-! ## Blocks (§3.1.1.3) -/

/-- What a compressed block leaves for the blocks after it. "Note that decoding tables are not always from the previous
Compressed_Block: Every decoding table can come from a dictionary. The Huffman tree comes from the previous
Compressed_Literals_Block" (§3.1.1.3) -/
structure Entropy where
  /-- "The previous Huffman tree, required by Treeless_Literals_Block type" (§3.1.1.3) -/
  tree : Option Huffman := none
  /-- "Previous Finite State Entropy (FSE) decoding tables, required by Repeat_Mode, for each symbol type (literals length codes,
  match length codes, offset codes)" (§3.1.1.3) -/
  tables : Option Tables := none
  /-- "List of "recent offsets" from the previous Compressed_Block" (§3.1.1.3) -/
  recent : Recent := .start
  /-- What the reference decoder's buffer has after it. -/
  history : History := {}

/-- What a Compressed_Block decodes to. "To decompress a compressed block, the compressed size must be provided from the
Block_Size field within Block_Header. A compressed block consists of two sections: a Literals_Section (Section 3.1.1.3.1) and a
Sequences_Section (Section 3.1.1.3.2). The results of the two sections are then combined to produce the decompressed data in
Sequence Execution (Section 3.1.1.4)." "Previous decoded data, up to a distance of Window_Size, or the beginning of the Frame,
whichever is smaller. Single_Segment_Flag will be set in the latter case" (§3.1.1.3): `block` has that size, and `c` those data.
"When all sequences are decoded, if there are literals left in the Literals_Section, these bytes are added at the end of the
block." "To decode the Sequences_Section, it's necessary to know its size. This size is deduced from the size of the
Literals_Section: Sequences_Section_Size = Block_Size - Literals_Section_Header - Literals_Section_Content" (§3.1.1.3.2) -/
def decodeBlock (c : Context) (before : Entropy) (block : ByteArray) : Except Error (ByteArray × Entropy) := do
  -- The literals are held to Block_Maximum_Size by every rule, also where what the block decodes to is not.
  let literals ← literalsSection c.rules c.literals c.room before.tree block
  let (executed, tables) ← match ← readSequencesHeader c.rules block literals.used before.tables with
    | none => pure ({ content := .empty, used := 0, recent := before.recent }, before.tables)
    | some header =>
      let stream := block.extract header.start block.size
      let some last := lastBit? stream | throw .sequencesStream
      let some (states, pos) := readStates header.tables stream last | throw .sequencesStream
      let executed ← runSequences c header.tables literals.bytes stream header.count pos states
        { content := .emptyWithCapacity (min c.most Gen.Zstd.mostBlock), used := 0, recent := before.recent }
      pure (executed, some header.tables)
  let size := executed.content.size + (literals.bytes.size - executed.used)
  if c.room.any (· < size) then throw .contentSize
  if c.most < size then throw .blockSize
  let content := if executed.used = 0 && executed.content.size = 0 then literals.bytes
    else appendSlice literals.bytes (literals.bytes.size - executed.used) executed.used executed.content
  return (content, { before with tree := literals.tree, tables, recent := executed.recent })

end Compression.Zstd
