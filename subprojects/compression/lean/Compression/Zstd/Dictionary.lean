import Compression.Zstd.Sequences

/-!
# Dictionaries (RFC 8878 §5)
-/

namespace Compression.Zstd

/-- What is known before a frame. "Dictionaries are not included in the compressed content but rather are provided out of band.
That is, the Dictionary_ID identifies which should be used, but this specification does not describe the mechanism by which the
dictionary is obtained prior to use during compression or decompression. A dictionary has a size, defined either by a buffer limit
or a file size" (§5) -/
structure Dictionary where
  /-- "Dictionary_ID can be any value, except 0 (which means no Dictionary_ID). It is used by decoders to check if they use the
  correct dictionary" (§5) -/
  id : Nat := 0
  /-- "These tables populate the Repeat Stats literals mode and Repeat distribution mode for sequence decoding." "It is finally
  followed by 3 offset values, populating repeat offsets (instead of using {1,4,8})" (§5). -/
  entropy : Entropy := {}
  /-- "Content: The rest of the dictionary is its content. The content acts as a "past" in front of data to be compressed or
  decompressed, so it can be referenced in sequence commands" (§5) -/
  content : ByteArray := .empty

/-- No dictionary. -/
def Dictionary.none : Dictionary := {}

/-- "Zstandard is compatible with "raw content" dictionaries, free of any format restriction, except that they must be at least 8
bytes. These dictionaries function as if they were just the content part of a formatted dictionary" (§5) -/
def Dictionary.raw (content : ByteArray) (rules : Rules := .standard) : Except Error Dictionary :=
  if ¬ rules.anyDictionary ∧ content.size < Gen.Zstd.leastRawDictionary then .error .dictionaryFormat else .ok { content }

/-- Whether an identifier is a reserved one. "Within private environments, any dictionary ID can be used. However, for frames and
dictionaries distributed in public space, Dictionary_ID must be attributed carefully. The following ranges are reserved for use
only with dictionaries that have been registered with IANA (see Section 7.4):" "Any other value for Dictionary_ID can be used by
private arrangement between participants" (§3.1.1.1.3) "If the frame is going to be distributed in a private environment, any
Dictionary_ID can be used. However, for public distribution of compressed frames, the following ranges are reserved and shall not
be used" (§5) "Work in progress includes development of dictionaries that will optimize compression and decompression of
particular types of data. Specification of such dictionaries for public use will necessitate registration of a code point from the
reserved range described in Section 3.1.1.1.3 and its association with a specific dictionary. At present, there are no such
dictionaries published for public use, so this document has made no immediate request of IANA to create such a registry" (§7.4):
there is no registry. A decoder does the same with all identifiers that it does not know (`Error.dictionary`), and so this is only
for those who write frames. -/
def isReservedId (id : Nat) : Bool := id < Gen.Zstd.reservedBelow || Gen.Zstd.reservedFrom ≤ id

/-- "Each repeat offset must have a value less than the dictionary size" (§5). Only its content can be copied: an offset is at
least 1 and at most the size of that, by erratum 9266 (`docs/spec-issues/zstandard-dictionary-offsets.md`). -/
def readRecent (bytes : ByteArray) (start : Nat) : Except Error Recent :=
  let offset (i : Nat) := little bytes (start + Gen.Zstd.dictionaryOffsetBytes * i) Gen.Zstd.dictionaryOffsetBytes
  let content := start + 3 * Gen.Zstd.dictionaryOffsetBytes
  let isNone (offset : Nat) := offset = 0 || bytes.size - content < offset
  if bytes.size < content || [offset 0, offset 1, offset 2].any isNone then .error .dictionaryFormat
  else .ok ⟨offset 0, offset 1, offset 2⟩

/-- The table of a symbol type in a dictionary, and the position after its description. -/
def dictionaryTable (rules : Rules) (symbols mostLog : Nat) (bytes : ByteArray) (start : Nat) : Except Error (Table × Nat) :=
  match readTable rules .fse_Compressed_Mode default none symbols mostLog bytes start with
  | .ok found => .ok found
  | .error _ => .error .dictionaryFormat

/-- What some bytes are as a dictionary, when nothing says of which kind they are: one of raw content, or "However, dictionaries
created by "zstd --train" in the reference implementation follow a specific format, described here" with "Magic_Number: 4 bytes
ID, value 0xEC30A437, little-endian format" and "Entropy_Tables: Follow the same format as the tables in compressed blocks." "They
are stored in the following order: Huffman table for literals, FSE table for offsets, FSE table for match lengths, and FSE table
for literals lengths" (§5). -/
def Dictionary.of (bytes : ByteArray) (rules : Rules := .standard) : Except Error Dictionary := do
  let head := Gen.Zstd.dictionaryMagicBytes + Gen.Zstd.dictionaryIdBytes
  if bytes.size < head || little bytes 0 Gen.Zstd.dictionaryMagicBytes ≠ Gen.Zstd.dictionaryMagic then
    return ← Dictionary.raw bytes rules
  let id := little bytes Gen.Zstd.dictionaryMagicBytes Gen.Zstd.dictionaryIdBytes
  -- "Dictionary_ID can be any value, except 0 (which means no Dictionary_ID)."
  if ¬ rules.anyDictionary ∧ id = 0 then throw .dictionaryFormat
  let (tree, used) ← match treeDescription rules (bytes.extract head bytes.size) with
    | .ok found => pure found
    | .error _ => throw .dictionaryFormat
  let (offsets, start) ← dictionaryTable rules (rules.offsetCode + 1) Gen.Zstd.mostOffsetLog bytes (head + used)
  let (matchLengths, start) ← dictionaryTable rules Gen.Zstd.matchLengthCodes.size Gen.Zstd.mostLengthLog bytes start
  let (literalsLengths, start) ← dictionaryTable rules Gen.Zstd.literalsLengthCodes.size Gen.Zstd.mostLengthLog bytes start
  let recent ← readRecent bytes start
  return {
    id
    entropy := { tree := some { tree with isDouble := true }, tables := some { literalsLengths, offsets, matchLengths }, recent }
    content := bytes.extract (start + 3 * Gen.Zstd.dictionaryOffsetBytes) bytes.size }

end Compression.Zstd
