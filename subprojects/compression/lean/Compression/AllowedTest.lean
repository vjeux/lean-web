import Compression.Deflate.Search
import Compression.Deflate.Send
import Compression.Deflate.Wrapped
import Compression.DictionaryCoding
import Compression.Zstd.Compress
import Compression.Zstd.Test

/-!
# What decoders take and no compressor may write (spec 062 FR3)

Each stream here is taken by the decoder of its format, and is none of those that `Compresses` has. That is shown with the format
`written`, which takes all of these: `compressed_streams_are_written`, `compressed_frames_are_written`.
-/

namespace Compression.AllowedTest

open Deflate

/-! ## DEFLATE -/

/-- An "a", and 258 more from one byte back. The length is the code 284 with five bits of 1, where the table has 285. -/
def tooLong : ByteArray := hex "4b1c f900 00"

/-- A block without data, whose code for literals and lengths has one symbol, the end of the block, with one bit. -/
def oneSymbol : ByteArray := hex "05c0 8108 0000 0000 207f eb03"

/-- spec 062 FR3, FR13: zlib takes both, and so do we (`docs/open-points.md`). What a compressor may write is taken by `written`
(`compressed_streams_are_written`), and that refuses them. The kernel would take long for the bytes of the first one. -/
def deflate_streams_that_nobody_writes : Bool :=
  let ends (stream : ByteArray) := ((written (fun _ _ => true) .standard .empty).decode stream).ended
  decode tooLong == ⟨⟨Array.replicate 259 0x61⟩, 5, .done⟩ && decode oneSymbol == ⟨.empty, 12, .done⟩ &&
  ends tooLong == .error .literalLengths && ends oneSymbol == .error .literalLengths

#guard deflate_streams_that_nobody_writes

/-- spec 062 FR3: no compressor writes a code for literals and lengths that has one symbol: the text lets only distances have a single code of
one bit (RFC 1951 §3.2.7). -/
theorem nobody_writes_one_symbol (input : ByteArray) (bits : List Bool) :
    Compresses .standard (fun _ _ => true) .empty input bits → pack bits ≠ oneSymbol := fun h e => by
  have h := congrArg Decoded.ended (compressed_streams_are_written h)
  rw [e] at h
  have : ((written (fun _ _ => true) .standard .empty).decode oneSymbol).ended ≠ .done := by decide +kernel
  exact this h

/-! ## zlib and gzip -/

/-- A zlib stream that says a window of 256 bytes, with one block of the fixed codes: an "a", 258 more, and three from a distance. -/
def fromBack (distance : Nat) : ByteArray :=
  let symbols : List Symbol := [.literal 0x61, .copy 258 1, .copy 3 distance]
  let body := headerOf true 1 ++ symbols.flatMap fixedBits ++ fixedLiteralBits Gen.Deflate.endOfBlock
  let output : ByteArray := ⟨Array.replicate 262 0x61⟩
  pack (numberBits 8 8 ++ numberBits 8 29 ++ body ++ List.replicate (8 * ((body.length + 7) / 8) - body.length) false ++
    bigEndianBits 4 (Adler32.of output).toNat)

/-- spec 062 FR3: a distance of 256 is in that window, and one of 257 is not (RFC 1950 §2.2). The decoder takes both, as all browsers do
(`docs/open-points.md`), and `Zlib.written`, which takes all that a compressor may write, only the first one. -/
def zlib_streams_that_nobody_writes : Bool :=
  let ends (distance : Nat) := ((Zlib.decode (fromBack distance)).ended, ((Zlib.written .standard []).decode (fromBack distance)).ended)
  ends 256 == (.done, .done) && ends 257 == (.done, .error (.deflate .distanceTooFar))

#guard zlib_streams_that_nobody_writes

/-- spec 062 FR3: XFL is 0, 2 or 4 and OS one of the numbers that are defined, and an extra field is a series of subfields, none of
them with SI2 = 0 (RFC 1952 §2.3.1, §2.3.1.1). A decoder looks at none of that. -/
theorem gzip_headers_that_nobody_writes :
    (List.range 256).filter Gzip.isExtraFlags = [0, 2, 4] ∧ (List.range 256).filter Gzip.isSystem = List.range 14 ++ [255] ∧
    [hex "", hex "4170 0100 07", hex "4170 0100 0778 7902 0008 09"].all Gzip.isExtra ∧
    -- A subfield that is cut, bytes that are none, and an ID that is reserved.
    ![hex "4170 0200 07", hex "010203", hex "4100 0000"].any Gzip.isExtra ∧
    ∀ c : Gzip.Choice, c.extraFlags = 9 ∨ c.system = 77 ∨ c.extra = some (hex "010203") → ¬ c.Fits := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun c h hc => ?_⟩
  rcases h with h | h | h
  · exact absurd (h ▸ hc.extraFlags) (by decide +kernel)
  · exact absurd (h ▸ hc.system) (by decide +kernel)
  · exact absurd (hc.extra _ h).2 (by decide +kernel)

/-! ## Zstandard -/

/-- A frame with the bit of the descriptor that has no meaning yet. -/
def unused : ByteArray := hex "28b5 2ffd 1000 1100 0068 69"

/-- One whose only sequence has a table for its literals length, with two symbols. RLE_Mode is for that. -/
def needless : ByteArray := Zstd.Test.frame (Zstd.Test.compressed [0x08, 0x61, 0x01, 0x94, 0x10, 0xF0, 0x07, 0x02, 0x00, 0x80])

/-- A frame that the encoder of Node 26.15.1 (Zstandard 1.6.0) writes for a text of 60 lines: a Huffman code, and three tables. -/
def ofNode : ByteArray :=
  hex "28b52ffd6035057d0700e2461517902779a03a2c15356b64b8dddda00829923800fb17052ec41ca50d5354565ce3bd6de6fe68cfad3adcd5" ++
  hex "c25c3cb63bdfb161bd50e4ba95ea95ed259f61e5f94ecc51da100400449c431f6a73a818a8a02e0c08015da8212edfff0e20c31ad503" ++
  hex "1124040c0521848c584e8c088dc6032f7a679ff678fca78b88ac2b71a94c366e28f7305edb8983b2eae0117ed44a0076f056eb86cdce" ++
  hex "57352f983c6d4797935a37493e82f858392b2ae77395c80ab64b87436d58aacbe8754f2a54aeb8b88bc79f5c587b3fbf825588d599cc" ++
  hex "595139db30a25a51b7feb2c17744ba8d9d5b8edc0bb05fe83e816707005d05"

/-- spec 062 FR3: decoders take both, and `Zstd.written`, which takes all that a compressor may write (`compressed_frames_are_written`), refuses
them (RFC 8878 §3.1.1.1.1.3, §3.1.1.3.2.1). A frame whose tables have a use is written. -/
def frames_that_nobody_writes : Bool :=
  let ends (frame : ByteArray) := ((Zstd.decode frame).ended, ((Zstd.written .standard .none).decode frame).ended)
  let d := Zstd.decode ofNode
  ends unused == (.done, .error .distribution) && ends needless == (.done, .error .distribution) &&
  ofNode.size == 249 && d.ended == .done && d.output.size == 1589 && (Zstd.written .standard .none).decode ofNode == d

#guard frames_that_nobody_writes

/-- spec 062 FR3, FR9: an identifier of a dictionary from the reserved ranges is no obstacle for a decoder, and nobody gives such a frame
to the public (RFC 8878 §5). -/
theorem frames_for_the_public :
    let named (id : List UInt8) : ByteArray := ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x03, 0x00] ++ id ++ [0x11, 0x00, 0x00, 0x68, 0x69]).toArray⟩
    let known (id : Nat) : Zstd.Dictionary := { id }
    Zstd.dictionaryIdOf? (named [1, 0, 0, 0]) = some 1 ∧ Zstd.dictionaryIdOf? (named [0, 0x80, 0, 0]) = some 32768 ∧
    Zstd.dictionaryIdOf? unused = some 0 ∧ [named [1, 0, 0, 0], named [0, 0x80, 0, 0], unused].map Zstd.isForThePublic = [false, true, true] ∧
    (Zstd.decode (named [1, 0, 0, 0]) (dictionary := known 1)).ended = .done ∧
    ∀ input bits, Zstd.CompressesInPublic .standard (known 1) input bits → pack bits ≠ named [1, 0, 0, 0] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun input bits h e => ?_⟩
  have := h.isFree 1 (by rw [e]; decide +kernel)
  exact absurd this (by decide +kernel)

/-- spec 062 FR3, FR9: the window of `dcz` "MUST be lower than this limit" (RFC 9842 §5): 7.5 MB is and 8 MB is not, and with a dictionary of
8,000,001 bytes the limit is 10,000,001.25. -/
theorem windows_that_a_server_may_say :
    let isBelow (window dictionarySize : Nat) : Bool := DictionaryCoding.isBelowLimit window dictionarySize
    isBelow (Zstd.windowSize 0x67) 16 ∧ !isBelow (Zstd.windowSize 0x68) 16 ∧ isBelow 10000001 8000001 ∧ !isBelow 10000002 8000001 ∧
    !isBelow 10000000 8000000 ∧ isBelow (2 ^ 27 - 1) (2 ^ 27) ∧ !isBelow (2 ^ 27) (2 ^ 27) := by
  decide +kernel

/-! ## Messages (RFC 7692 §7.3) -/

/-- spec 062 FR12: a block that aligns, behind "Hello" in a block with the fixed codes, is what zlib writes when it flushes. -/
theorem flushed_messages :
    let hello := headerOf false 1 ++ ("Hello".toUTF8.toList.map Symbol.literal).flatMap fixedBits ++ fixedLiteralBits Gen.Deflate.endOfBlock
    pack (hello ++ alignment hello.length) = hex "f248 cdc9 c907 0000 00ff ff" ∧ payloadOf hello = hex "f248 cdc9 c907 00" := by
  decide +kernel

/-- spec 062 FR12: the compressed data of a zlib stream, and a zlib stream of compressed data. -/
theorem zlib_and_messages :
    Zlib.remove (hex "789c f348 cdc9 c907 0005 8c01 f5") = hex "f348 cdc9 c907 00" ∧
    Zlib.complement (hex "f348 cdc9 c907 00") "Hello".toUTF8 = hex "7801 f348 cdc9 c907 0005 8c01 f5" ∧
    ([10, 11, 15].map fun bits => ({ windowBits := bits } : Agreement).isRecommended) = [true, true, true] ∧
    ([8, 9].map fun bits => ({ windowBits := bits } : Agreement).isRecommended) = [false, false] := by
  decide +kernel

end Compression.AllowedTest
