import Compression.Gen.Zstd.Coding
import Compression.XxHash.Digest
import Compression.Zstd.Dictionary

/-!
# Zstandard frames (RFC 8878 §3.1)

"This document describes the Zstandard format" (§1). "Despite use of the word "standard" as part of its name, readers are advised
that this document is not an Internet Standards Track specification; it is being published for informational purposes only" (§1)
"The purpose of this document is to define a lossless compressed data format that is a) independent of the CPU type, operating
system, file system, and character set and b) suitable for file compression and pipe and streaming compression, using the
Zstandard algorithm." "The data can be produced or consumed, even for an arbitrarily long sequentially presented input data
stream, using only an a priori bounded amount of intermediate storage; hence, it can be used in data communications. The format
uses the Zstandard compression method, and an optional xxHash-64 checksum method [XXHASH], for detection of data corruption" (§3)

What its words mean: "frame: Content compressed by Zstandard is transformed into a Zstandard frame. Multiple frames can be
appended into a single file or stream. A frame is completely independent, has a defined beginning and end, and has a set of
parameters that tells the decoder how to decompress it." "block: A frame encapsulates one or multiple blocks. Each block contains
arbitrary content, which is described by its header, and has a guaranteed maximum content size that depends upon frame parameters.
Unlike frames, each block depends on previous blocks for proper decoding. However, each block can be decompressed without waiting
for its successor, allowing streaming operations" (§2) "Each frame is independent and can be decompressed independently of other
frames." "There are two frame formats defined for Zstandard: Zstandard frames and skippable frames. Zstandard frames contain
compressed data, while skippable frames contain custom user metadata" (§3.1)

"A compliant decompressor must be able to decompress at least one working set of parameters that conforms to the specifications
presented here. It may also ignore informative fields, such as the checksum. Whenever it does not support a parameter defined in
the compressed stream, it must produce an unambiguous error code and associated error message explaining which parameter is
unsupported" (§3): `Rules.standard` supports all parameters, and a limit has its own name (`Limit`). A checksum is not ignored,
but checked: erratum 9228 corrects this paragraph (`docs/spec-issues/zstandard-checksums.md`). "It is highly recommended to
fuzz-test (i.e., provide invalid, unexpected, or random input and verify safe operation of) decoder implementations to test and
harden their capability to detect bad frames and deal with them without any adverse system side effect" (§8): `cargo xtask
differential compression/node` does that against the reference decoder. "A decoder has to demonstrate capabilities to detect and
prevent any kind of data tampering in the compressed frame from triggering system faults, such as reading or writing beyond
allowed memory ranges. This can be guaranteed by either the implementation language or careful bound checkings. Of particular note
is the encoding of Number_of_Sequences values that cause the decoder to read into the block header (and beyond), as well as the
indication of a Frame_Content_Size that is smaller than the actual decompressed data, in an attempt to trigger a buffer overflow"
(§8): it is a function of bytes in Lean, which reads nothing beyond an array.

An element is the header of a frame, that of a block, a block, or a byte of one that is not compressed. A compressed block is read
whole, because its streams begin at their ends.
-/

namespace Compression.Zstd

/-! ## The header of a frame (§3.1.1.1) -/

structure Header where
  /-- Window_Size. "This provides guarantees about the minimum memory buffer required to decompress a frame. This information is
  important for decoders to allocate enough memory." "The minimum memory buffer size is called Window_Size" (§3.1.1.1.2) -/
  window : Nat
  /-- Frame_Content_Size, when it is there. "This is the original (uncompressed) size. This information is optional" (§3.1.1.1.4)
  -/
  size : Option Nat
  /-- Dictionary_ID, 0 when it is not there. "This is a field of variable size, which contains the ID of the dictionary required
  to properly decode the frame. This field is optional. When it's not present, it's up to the decoder to know which dictionary to
  use" (§3.1.1.1.3): it is the one that `decode` is given. -/
  dictionary : Nat
  hasChecksum : Bool
deriving Repr, DecidableEq

/-- Block_Maximum_Size, "the smallest of" Window_Size and 128 KB. "Block_Maximum_Size is constant for a given frame." "The
reasoning for this limit is that a decoder can read this information at the beginning of a frame and use it to allocate buffers.
The guarantees on the size of blocks ensure that the buffers will be large enough for any following block of the valid frame"
(§3.1.1.2.4) -/
def Header.most (h : Header) : Nat := min h.window Gen.Zstd.mostBlock

/-- How much room the reference decoder makes for the content of a frame: a window, two blocks and a little more, or all of the content when that is less. -/
def Header.needs (h : Header) : Nat :=
  let ring := max h.window 1024 + 2 * h.most + 64
  h.size.elim ring (min · ring)

/-- How much content a frame may have before a decoder says that it is more than its size, if that is said before the end. The text does not say when a
decoder has to see it. The reference decoder sees it at once when it has made no more room than for the content, and otherwise at the end; and `before` is how
much room it has from other frames. -/
def Header.room (h : Header) (before : Nat) : Option Nat :=
  let own := max before h.needs
  h.size.bind fun size => if size ≤ own then some own else none

/-- "windowLog = 10 + Exponent; windowBase = 1 << windowLog; windowAdd = (windowBase / 8) * Mantissa; Window_Size = windowBase +
windowAdd;" (§3.1.1.1.2) -/
def windowSize (descriptor : Nat) : Nat :=
  Gen.Zstd.Window_Size (Gen.Zstd.Exponent.of descriptor) (Gen.Zstd.Mantissa.of descriptor)

/-- Frame_Content_Size. "Frame_Content_Size uses a variable number of bytes, provided by FCS_Field_Size. FCS_Field_Size is
provided by the value of Frame_Content_Size_Flag. FCS_Field_Size can be equal to 0 (not present), 1, 2, 4, or 8 bytes."
"Frame_Content_Size format is little-endian. When FCS_Field_Size is 1, 4, or 8 bytes, the value is read directly. When
FCS_Field_Size is 2, the offset of 256 is added. It's allowed to represent a small size (for example, 18) using any compatible
variant" (§3.1.1.1.4) "Frame_Content_Size_Flag provides FCS_Field_Size, which is the number of bytes used by Frame_Content_Size
according to Table 4:" "When Frame_Content_Size_Flag is 0, FCS_Field_Size depends on Single_Segment_Flag: if Single_Segment_Flag
is set, FCS_Field_Size is 1. Otherwise, FCS_Field_Size is 0; Frame_Content_Size is not provided" (§3.1.1.1.1.1) -/
def readContentSize (flag : Nat) (isSingle : Bool) : Reader Error (Option Nat) := do
  let bytes := (if isSingle then Gen.Zstd.FCS_Field_Size_of_segment else Gen.Zstd.FCS_Field_Size)[flag]!
  if bytes = 0 then pure none
  else return some ((← .number (8 * bytes)) + if bytes = 2 then Gen.Zstd.contentSizeOffset else 0)

/-- Frame_Header, after the magic number. "The first header's byte is called the Frame_Header_Descriptor. It describes which other
fields are present. Decoding this byte is enough to tell the size of Frame_Header" (§3.1.1.1.1) "The Window_Descriptor byte is
optional. When Single_Segment_Flag is set, Window_Descriptor is not present. In this case, Window_Size is Frame_Content_Size,
which can be any value from 0 to 2^(64) - 1 bytes (16 ExaBytes)" (§3.1.1.1.2) "Dictionary_ID field size is provided by
DID_Field_Size. DID_Field_Size is directly derived from the value of Dictionary_ID_Flag." "Format is little-endian. It is
permitted to represent a small ID (for example, 13) with a large 4-byte dictionary ID, even if it is less efficient" (§3.1.1.1.3)

"If this flag is set, data must be regenerated within a single continuous memory segment. In this case, Window_Descriptor byte is
skipped, but Frame_Content_Size is necessarily present. As a consequence, the decoder must allocate a memory segment of a size
equal to or larger than Frame_Content_Size" (§3.1.1.1.1.2): the output is one segment here, whatever the flag says. "In order to
protect the decoder from unreasonable memory requirements, a decoder is allowed to reject a compressed frame that requests a
memory size beyond the decoder's authorized range. For broader compatibility, decoders are recommended to support memory sizes of
at least 8 MB. This is only a recommendation; each decoder is free to support higher or lower limits, depending on local
limitations" (§3.1.1.1.1.2): without a limit every size is supported, and a limit is told by its name.

"A decoder compliant with this specification version shall not interpret this bit. It might be used in a future version to signal
a property that is not mandatory to properly decode the frame" (§3.1.1.1.1.3): that bit isn't looked at. "This bit is reserved for
some future feature" (§3.1.1.1.1.4): that one is, after the other fields, as in the reference decoder. "If this flag is set, a
32-bit Content_Checksum will be present at the frame's end" (§3.1.1.1.1.5) -/
def readFrameHeader : Reader Error Header := do
  let descriptor ← .number 8
  let isSingle := Gen.Zstd.Single_Segment_Flag.of descriptor = 1
  let window ← (if isSingle then pure none else return some (windowSize (← .number 8)) : Reader Error (Option Nat))
  let dictionary ← .number (8 * Gen.Zstd.DID_Field_Size[Gen.Zstd.Dictionary_ID_Flag.of descriptor]!)
  let size ← readContentSize (Gen.Zstd.Frame_Content_Size_Flag.of descriptor) isSingle
  if Gen.Zstd.reserved.of descriptor ≠ 0 then .fail .reserved
  else
    let hasChecksum := Gen.Zstd.Content_Checksum_Flag.of descriptor = 1
    pure { window := window.getD (size.getD 0), size, dictionary, hasChecksum }

/-! ## The elements of a frame -/

/-- What stays the same in a frame. -/
structure Frame where
  header : Header
  /-- Where in the output its content begins. -/
  start : Nat

/-- The frame as if it did not say how much content it has. -/
def Frame.unsized (f : Frame) : Frame := { f with header := { f.header with size := none } }

/-- What a block of `size` bytes leaves, for a decoder that puts it into its buffer, `piece` bytes at a time. -/
def Frame.wrote (rules : Rules) (f : Frame) (piece size : Nat) (e : Entropy) : Entropy :=
  if rules.ring.isNone then e else { e with history := e.history.wrote (max rules.buffer f.header.needs) f.header.size f.header.most piece size }

/-- Where in a frame a decoder is. "After Magic_Number and Frame_Header, there are some number of blocks. Each frame must have at
least 1 block, but there is no upper limit on the number of blocks per frame" (§3.1.1.2). "Data_Block: Detailed in Section
3.1.1.2. This is where data appears" (§3.1.1) -/
inductive State where
  /-- At the magic number. -/
  | start
  /-- In a skippable frame, at the size of its data. -/
  | skippable
  /-- At the data of a skippable frame, of which there are `more` bytes after the first one. -/
  | userData (more : Nat)
  /-- At the header of a block. -/
  | block (f : Frame) (e : Entropy)
  /-- In a Raw_Block, with `more` bytes after the next one. "Raw_Block: This is an uncompressed block. Block_Content contains
  Block_Size bytes" (§3.1.1.2.2) -/
  | raw (f : Frame) (e : Entropy) (isLast : Bool) (more : Nat)
  /-- At the byte of an RLE_Block. "RLE_Block: This is a single byte, repeated Block_Size times. Block_Content consists of a
  single byte. On the decompression side, this byte must be repeated Block_Size times" (§3.1.1.2.2) -/
  | repeated (f : Frame) (e : Entropy) (isLast : Bool) (size : Nat)
  /-- At a Compressed_Block, with `more` bytes after the first one. "Compressed_Block: This is a compressed block as described in
  Section 3.1.1.3. Block_Size is the length of Block_Content, namely the compressed data. The decompressed size is not known, but
  its maximum possible value is guaranteed (see below)" (§3.1.1.2.2) -/
  | compressed (f : Frame) (e : Entropy) (isLast : Bool) (more : Nat)
  /-- At Content_Checksum. -/
  | checksum (f : Frame)

/-- The byte `i` of a magic number, "4 bytes, little-endian format": 0xFD2FB528 for a Zstandard frame (§3.1.1), and for a
skippable one "0x184D2A5?, which means any value from 0x184D2A50 to 0x184D2A5F" (§3.1.2). A decoder sees at once when the number
begins like neither. Gives which of the two are still possible. -/
def magicByte (i : Nat) (possible : Bool × Bool) : Reader Error (Bool × Bool) := do
  let b ← .number 8
  let own (magic : Nat) : Nat := magic / 256 ^ i % 256
  -- Of a skippable frame's first byte only the upper half is fixed.
  let half := if i = 0 then 16 else 1
  match possible.1 && b = own Gen.Zstd.Magic_Number, possible.2 && b / half = own Gen.Zstd.skippableMagic / half with
  | false, false => .fail .magic
  | is1, is2 => pure (is1, is2)

/-- The magic number. Gives whether it is that of a Zstandard frame. -/
def readMagic : Reader Error Bool := do
  let possible ← magicByte 0 (true, true)
  let possible ← magicByte 1 possible
  let possible ← magicByte 2 possible
  let possible ← magicByte 3 possible
  pure possible.1

/-- The end of a block, with the last piece of its content. "The frame will end after this last block. It may be followed by an
optional Content_Checksum (see Section 3.1.1)" (§3.1.1.2.1), and the content has the size that the header gives. `decoded` is how
much of it there is. -/
def endBlock (f : Frame) (e : Entropy) (isLast : Bool) (piece : Piece) (decoded : Nat) : Reader Error (Next State) :=
  if !isLast then pure (.more piece (.block f e))
  else if f.header.size.any (· ≠ decoded) then .fail .contentSize
  else if f.header.hasChecksum then pure (.more piece (.checksum f))
  else pure (.last piece)

/-- Block_Header: "The lowest bit (Last_Block) signals whether this block is the last one" (§3.1.1.2.1), "The next 2 bits
represent the Block_Type" (§3.1.1.2.2) and "The upper 21 bits of Block_Header represent the Block_Size. When Block_Type is
Compressed_Block or Raw_Block, Block_Size is the size of Block_Content (hence excluding Block_Header). When Block_Type is
RLE_Block, since Block_Content's size is always 1, Block_Size represents the number of times this byte must be repeated"
(§3.1.1.2.3). A Compressed_Block has two sections, each with a byte at least. -/
def readBlockHeader (rules : Rules) (f : Frame) (e : Entropy) (decoded : Nat) : Reader Error (Next State) := do
  let header ← .number (8 * Gen.Zstd.blockHeaderBytes)
  let isLast := Gen.Zstd.Last_Block.of header = 1
  let size := Gen.Zstd.Block_Size.of header
  let empty := endBlock (if rules.skipsEmpty && isLast then f.unsized else f) e isLast .nothing decoded
  match Gen.Zstd.BlockType.of (Gen.Zstd.Block_Type.of header), size with
  | .raw_Block, 0 => empty
  | .raw_Block, more + 1 =>
    if rules.holdsBlocks ∧ f.header.most < size then .fail .blockSize else pure (.more .nothing (.raw f (f.wrote rules rules.rawPiece size e) isLast more))
  -- An RLE_Block has its byte, so it is one byte of Block_Content, whatever its Block_Size; in a frame without content Block_Maximum_Size is 0. The reference
  -- decoder takes one that repeats its byte no time there when it decodes the frame at once (`Rules.holdsEmptyRepeat`).
  | .rle_Block, _ =>
    if rules.holdsBlocks ∧ f.header.most = 0 ∧ ¬ (size = 0 ∧ ¬ rules.holdsEmptyRepeat) then .fail .blockSize
    else pure (.more .nothing (.repeated f (f.wrote rules size size e) isLast size))
  | .compressed_Block, 0 => if rules.skipsEmpty then empty else .fail .literalsEnd
  | .compressed_Block, more + 1 =>
    if f.header.most < size then .fail .blockSize else pure (.more .nothing (.compressed f e isLast more))
  | .reserved, _ => .fail .blockType

/-- The window that a frame asks for, for a limit. "To properly decode compressed data, a decoder will need to allocate a buffer
of at least Window_Size bytes. In order to protect decoders from unreasonable memory requirements, a decoder is allowed to reject
a compressed frame that requests a memory size beyond the decoder's authorized range. For improved interoperability, it's
recommended for decoders to support values of Window_Size up to 8 MB and for encoders not to generate frames requiring a
Window_Size larger than 8 MB. It's merely a recommendation though, and decoders are free to support higher or lower limits,
depending on local limitations" (§3.1.1.1.2). -/
def State.window : State → Nat
  | .start | .skippable | .userData _ => 0
  | .block f _ | .raw f _ _ _ | .repeated f _ _ _ | .compressed f _ _ _ | .checksum f => f.header.window

/-- What the next block of a frame is decoded in. -/
def Frame.context (rules : Rules) (dictionary : Dictionary) (f : Frame) (h : History) (out : ByteArray) : Context :=
  let decoded := out.size - f.start
  -- The smallest window of the reference decoder has 1,024 bytes.
  let window := max f.header.window Gen.Zstd.leastWindow
  let isKnown := (rules.keepsDictionary || !rules.dictionaryByBlock || decoded < f.header.window) && !(rules.ring.isSome && h.isAgain)
  { rules
    window := f.header.window
    most := if rules.holdsDecoded then f.header.most else Gen.Zstd.mostBlock
    literals := f.header.most
    room := (f.header.room rules.buffer).map (· - decoded)
    known := if isKnown then dictionary.content else .empty
    out, start := f.start
    history := rules.ring.map fun isHeld => (h, h.reach isHeld window decoded) }

/-- The next element. -/
def next (rules : Rules) (dictionary : Dictionary) : State → (out : ByteArray) → Reader Error (Next State)
  | .start, out => do
    if ← readMagic then
      let header ← readFrameHeader
      if header.dictionary ≠ 0 ∧ header.dictionary ≠ dictionary.id then .fail .dictionary
      else pure (.more .nothing (.block { header, start := out.size } dictionary.entropy))
    else pure (.more .nothing .skippable)
  | .skippable, _ => do
    match ← .number (8 * Gen.Zstd.frameSizeBytes) with
    | 0 => pure (.last .nothing)
    | more + 1 => pure (.more .nothing (.userData more))
  | .userData more, _ => do
    .skip (8 * (more + 1))
    pure (.last .nothing)
  | .block f e, out => readBlockHeader rules f e (out.size - f.start)
  | .raw f e isLast more, out => do
    let b ← .number 8
    let decoded := out.size - f.start + 1
    if (f.header.room rules.buffer).any (· < decoded) then .fail .contentSize
    else match more with
      | 0 => endBlock f e isLast (.byte b.toUInt8) decoded
      | more + 1 => pure (.more (.byte b.toUInt8) (.raw f e isLast more))
  | .repeated f e isLast size, out => do
    let b ← .number 8
    let decoded := out.size - f.start + size
    if rules.holdsBlocks ∧ f.header.most < size then .fail .blockSize
    else if (f.header.room rules.buffer).any (· < decoded) then .fail .contentSize
    else endBlock f e isLast (.bytes ⟨Array.replicate size b.toUInt8⟩) decoded
  | .compressed f e isLast more, out => do
    let block ← .bytes (more + 1)
    match decodeBlock (f.context rules dictionary e.history out) e block with
    | .error e => .fail e
    | .ok (content, e) => endBlock f (f.wrote rules content.size content.size e) isLast (.bytes content) (out.size - f.start + content.size)
  | .checksum f, out => do
    let check ← .number (8 * Gen.Zstd.checksumBytes)
    if check = (XxHash.digest64 (out.extract f.start out.size)).toNat % 2 ^ 32 then pure (.last .nothing) else .fail .checksum

/-! ## Decoding -/

/-- Zstandard frames, and skippable ones. "From a compliant decoder perspective, skippable frames simply need to be skipped, and
their content ignored, resuming decoding after the skippable frame" (§3.1.2). -/
@[inline] def format (rules : Rules) (dictionary : Dictionary) : Format State Error where
  start := .start
  next := next rules dictionary
  budget left _ := left
  window := State.window

/-- What the first frame of some data decodes to. `dictionary` is one that both sides know. "This dictionary must then be
available at the decoder for decompression of the payload to be possible. While this document does not specify how to acquire a
dictionary for a given compressed payload, it is worth noting that third-party dictionaries may interact unexpectedly with a
decoder, leading to possible memory or other resource-exhaustion attacks" (§8): a dictionary is data like a frame here, so what it
can do is what this function does with it. "An attacker may provide correctly formed compressed frames with unreasonable memory
requirements" (§8): `limits` is for them. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (dictionary : Dictionary := .none) :
    Decoded Error :=
  (format rules dictionary).decode data limits

/-- An element of a frame as one of a file: after a frame ends, another may begin. -/
@[inline] def inFile : Next State → Next State
  | .last p => .more p .start
  | element => element

/-- "Zstandard compressed data is made up of one or more frames" (§3.1). -/
@[inline] def frames (rules : Rules) (dictionary : Dictionary) : Format State Error where
  start := .start
  next s out := do pure (inFile (← next rules dictionary s out))
  budget left _ := left
  window := State.window

/-- What a file of frames decodes to, or a body with the content coding `Gen.Zstd.coding`, "A stream of bytes compressed using the
Zstandard protocol" (§7.2). IANA registered more names for such data (§7): the media type `Gen.Zstd.mediaType` with the file
extension `Gen.Zstd.extension`, and the suffix `Gen.Zstd.suffix` of other media types. The text before this one had no limit of
the block's size for a Raw_Block; here every block has it. "The decompressed content of multiple concatenated frames is the
concatenation of each frame's decompressed content" (§3.1). -/
def decodeFrames (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (dictionary : Dictionary := .none) :
    Decoded Error :=
  (frames rules dictionary).decodeAll (· matches .start) data limits

/-- The limits of a body with the content coding `Gen.Zstd.coding`. "When used with HTTP, the "zstd" content coding token signals
to the decoder that the content is Zstandard-compressed. An important property of Zstandard-compressed content is its Window_Size
([RFC8878], Section 3.1.1.1.2), which describes the maximum distance for back-references and therefore how much of the content
must be kept in memory during decompression" (RFC 9659 §1). "To ensure interoperability, when using the "zstd" content coding,
decoders MUST support a Window_Size of up to and including 8 MB" (RFC 9659 §3). "Note that decoders still need to take into
account that they can receive oversized frames that do not follow the window size limit specified in this document and fail
decoding when such invalid frames are received" (RFC 9659 §4): they end with the limit `window`. The key words are those of BCP 14
(RFC 9659 §2). -/
def codingLimits : Limits := { window := some Gen.Zstd.mostCodingWindow }

/-! ## What is stored beside the data (§3.1.2, §8) -/

/-- A skippable frame. "Skippable frames allow the insertion of user-defined metadata into a flow of concatenated frames" (§3.1.2)
-/
structure Skippable where
  /-- Which of the 16 magic numbers it has: "All 16 values are valid to identify a skippable frame." -/
  variant : Nat
  /-- "User_Data: This field can be anything. Data will just be skipped by the decoder." (§3.1.2) -/
  userData : ByteArray
deriving DecidableEq

/-- The skippable frame that some bytes begin with, and how many bytes it has. "Frame_Size: This is the size, in bytes, of the
following User_Data (without including the magic number nor the size field itself). This field is represented using 4 bytes,
little-endian format, unsigned 32 bits. This means User_Data can't be bigger than (2^(32) -1) bytes" (§3.1.2) -/
def skippableAt? (data : ByteArray) (start : Nat) : Option (Skippable × Nat) :=
  let content := start + Gen.Zstd.magicBytes + Gen.Zstd.frameSizeBytes
  if data.size < content then none
  else
    let magic := little data start Gen.Zstd.magicBytes
    let stop := content + little data (start + Gen.Zstd.magicBytes) Gen.Zstd.frameSizeBytes
    if magic / 16 ≠ Gen.Zstd.skippableMagic / 16 || data.size < stop then none
    else some (⟨magic % 16, data.extract content stop⟩, stop - start)

/-- The skippable frames of a file from `start` on, as far as its frames are whole: `fuel` of them at most. -/
def skippablesFrom (rules : Rules) (dictionary : Dictionary) (data : ByteArray) : (fuel start : Nat) → List Skippable
  | 0, _ => []
  | fuel + 1, start => match skippableAt? data start with
    | some (found, size) => found :: skippablesFrom rules dictionary data fuel (start + size)
    | none =>
      let frame := decode (data.extract start data.size) {} rules dictionary
      match frame.ended with
      | .done => skippablesFrom rules dictionary data fuel (start + frame.used)
      | _ => []

/-- The skippable frames of a file, whose other frames are whole by `rules`, as in `decodeFrames`. "It should be noted that a
skippable frame can be used to watermark a stream of concatenated frames embedding any kind of tracking information (even just a
Universally Unique Identifier (UUID)). Users wary of such possibility should scan the stream of concatenated frames in an attempt
to detect such frames for analysis or removal" (§3.1.2). "As discussed in Section 3.1.2, it is possible to store arbitrary user
metadata in skippable frames. While such frames are ignored during decompression of the data, they can be used as a watermark to
track the path of the compressed payload" (§8) -/
def skippables (data : ByteArray) (rules : Rules := .standard) (dictionary : Dictionary := .none) : List Skippable :=
  skippablesFrom rules dictionary data data.size 0

end Compression.Zstd
