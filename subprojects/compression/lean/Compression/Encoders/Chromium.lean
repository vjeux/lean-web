import Compression.Encoders.Zlib.Stream

/-!
# `CompressionStream` in Chromium

`compression_stream.cc` and `deflate_transformer.cc` of the pinned Chromium: each chunk that a page writes goes to its copy of zlib with the level 6, a window of 32 KiB, a memory level of 8 and the default strategy, and
what zlib gives comes out in pieces of up to 16,384 bytes. Nothing comes out for a chunk with which no block ends.

What a stream pins (spec 062 FR17): zlib as Chromium has it in the pinned version; the level 6; a window of 15 bits; the memory level 8; `Z_DEFAULT_STRATEGY`; the header of gzip without flags, with an MTIME of 0, an XFL of 0 and an
OS of 3; and buffers of 16,384 bytes. The bytes depend on the chunks (`Compression.Encoders.ChromiumTest`): the window slides one byte earlier when the input ends there.

It follows these files of Chromium 159.0.8154.112:
<https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/compression/compression_stream.cc>,
<https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/compression/deflate_transformer.cc>.
-/

namespace Compression.Encoders

namespace Chromium

/-- `configuration_table[6]`. -/
def config : Zlib.Config := { good := 8, lazy := 16, nice := 128, chain := 128, hash := .chromium }

/-- `DeflateTransformer::DeflateTransformer`, with `deflate_level` of `CompressionStream::CompressionStream`. -/
def start (format : StreamFormat) : Zlib.Stream := { format, level := 6, config, endsAtOnce := true }

/-- `DeflateTransformer::kBufferSize` -/
def bufferSize : Nat := 16384

/-- The loop of `DeflateTransformer::Deflate`: `deflate` for a buffer after the other, until one is not full. Each that has something in it is a piece. A call that finds nothing to do leaves the buffer empty, so that every call
but the last one gets further (`Zlib.Stream.left`). -/
def deflate (s : Zlib.Stream) (input : ByteArray) (isLast : Bool) (pos : Nat) (pieces : List ByteArray) : List ByteArray × Zlib.Stream :=
  let before := s.left input pos
  let { stream := s, pos, .. } := s.deflate input pos isLast bufferSize
  let pieces := if s.state.given.isEmpty then pieces else s.state.given :: pieces
  if _h : s.state.room = 0 ∧ Zlib.IsLess (s.left input pos) before then deflate s input isLast pos pieces else (pieces.reverse, s)
termination_by s.left input pos
decreasing_by exact _h.2

/-- `DeflateTransformer::Transform` for each chunk, and `DeflateTransformer::Flush`: the pieces that come out for each of them, and at last those of the end. -/
def pieces : (chunks : List ByteArray) → Zlib.Stream → List (List ByteArray)
  | [], s => [(deflate s .empty true 0 []).1]
  | chunk :: chunks, s =>
    let (own, s) := deflate s chunk false 0 []
    own :: pieces chunks s

/-- spec 062 FR17: what `CompressionStream` gives for the chunks that a page writes: the pieces for each chunk, and those for the end. -/
def compress (format : StreamFormat) (chunks : List ByteArray) : List (List ByteArray) := pieces chunks (start format)

end Chromium

end Compression.Encoders
