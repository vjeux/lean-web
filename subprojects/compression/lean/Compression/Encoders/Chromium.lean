import Compression.Adler32
import Compression.Crc32
import Compression.Encoders.Zlib.Deflate
import Compression.Format

/-!
# `CompressionStream` in Chromium

`compression_stream.cc` and `deflate_transformer.cc` of the pinned Chromium: each chunk that a page writes goes to its copy of zlib with the level 6, a window of 32 KiB, a memory level of 8 and the default strategy, and
what zlib gives comes out in pieces of up to 16,384 bytes. Nothing comes out for a chunk with which no block ends.

What a stream pins (spec 062 FR17): zlib as Chromium has it in the pinned version; the level 6; a window of 15 bits; the memory level 8; `Z_DEFAULT_STRATEGY`; the header of gzip without flags, with an MTIME of 0, an XFL of 0 and an
OS of 3; and buffers of 16,384 bytes. The bytes depend on the chunks (`Compression.Encoders.ChromiumTest`): the window slides one byte earlier when the input ends there.
-/

namespace Compression.Encoders

/-- The formats of `CompressionStream` that all three browsers have (`LookupCompressionFormat`). -/
inductive StreamFormat where
  /-- `gzip` -/
  | gzip
  /-- `deflate`, which is zlib's -/
  | deflate
  /-- `deflate-raw` -/
  | deflateRaw
deriving Repr, DecidableEq

/-- The format with a name; any other name is a `TypeError`. -/
def StreamFormat.named : String → Option StreamFormat
  | "gzip" => some gzip
  | "deflate" => some deflate
  | "deflate-raw" => some deflateRaw
  | _ => none

namespace Zlib

/-- What `deflate` writes in front of the blocks: the header of zlib with the bits for the level, or that of gzip without anything that is optional. -/
def headerOf (level : Nat) : StreamFormat → ByteArray
  | .deflateRaw => .empty
  | .deflate =>
    -- `(Z_DEFLATED + ((s->w_bits - 8) << 4)) << 8`
    let first := (8 + 7 * 16) * 256
    let flags := if level < 2 then 0 else if level < 6 then 1 else if level = 6 then 2 else 3
    let header := first + flags * 64
    let header := header + (31 - header % 31)
    ⟨#[(header / 256).toUInt8, header.toUInt8]⟩
  | .gzip => ⟨#[31, 139, 8, 0, 0, 0, 0, 0, if level = 9 then 2 else if level < 2 then 4 else 0, 3]⟩

/-- What it writes behind them, of a checksum and of how many bytes there were. -/
def trailerOf (check : UInt32) (total : Nat) : StreamFormat → ByteArray
  | .deflateRaw => .empty
  -- `putShortMSB`
  | .deflate => ⟨#[(check >>> 24).toUInt8, (check >>> 16).toUInt8, (check >>> 8).toUInt8, check.toUInt8]⟩
  | .gzip =>
    let total := total.toUInt32
    ⟨#[check.toUInt8, (check >>> 8).toUInt8, (check >>> 16).toUInt8, (check >>> 24).toUInt8,
      total.toUInt8, (total >>> 8).toUInt8, (total >>> 16).toUInt8, (total >>> 24).toUInt8]⟩

/-- A stream that is written (`z_stream`): what `deflate` keeps, the checksum of the input so far, and how much of it there was. -/
structure Stream where
  format : StreamFormat
  level : Nat
  config : Config
  state : State := {}
  check : UInt32 := if format = .gzip then 0 else 1
  total : Nat := 0
  /-- Whether the header has been written. -/
  hasBegun : Bool := false

/-- The header goes in front of what the first call gives. -/
def Stream.begin (s : Stream) : Stream :=
  if s.hasBegun then s
  else { s with hasBegun := true, state := { s.state with out := { s.state.out with bytes := s.state.out.bytes ++ headerOf s.level s.format } } }

/-- What has been written so far and nobody has taken is taken. -/
def Stream.take (s : Stream) : ByteArray × Stream :=
  let { bytes, buffer, valid } := s.state.out
  (bytes, { s with state := { s.state with out := { bytes := .empty, buffer, valid } } })

/-- `deflate` with some input and `Z_NO_FLUSH`, as often as it needs room: what comes out. -/
def Stream.write (s : Stream) (input : ByteArray) : ByteArray × Stream :=
  let s := s.begin
  let check := match s.format with
    | .gzip => Crc32.update s.check input
    | .deflate => Adler32.update s.check input
    | .deflateRaw => s.check
  Stream.take { s with check, total := s.total + input.size, state := s.state.write s.config input }

/-- `deflate` with `Z_FINISH`: the rest. -/
def Stream.finish (s : Stream) : ByteArray :=
  let s := s.begin
  (s.state.finish s.config).out.bytes ++ trailerOf s.check s.total s.format

end Zlib

namespace Chromium

/-- `configuration_table[6]`. -/
def config : Zlib.Config := { good := 8, lazy := 16, nice := 128, chain := 128, hashesFour := true }

/-- `DeflateTransformer::DeflateTransformer`, with `deflate_level` of `CompressionStream::CompressionStream`. -/
def start (format : StreamFormat) : Zlib.Stream := { format, level := 6, config }

/-- `DeflateTransformer::kBufferSize` -/
def bufferSize : Nat := 16384

/-- The loop of `DeflateTransformer::Deflate`: some bytes in buffers that are full but for the last one, which has something in it. `fuel` is as many as there can be. -/
def buffers (bytes : ByteArray) : (fuel at_ : Nat) → List ByteArray
  | 0, _ => []
  | fuel + 1, at_ => if bytes.size ≤ at_ then [] else bytes.extract at_ (at_ + bufferSize) :: buffers bytes fuel (at_ + bufferSize)

/-- `DeflateTransformer::Transform` for each chunk, and `DeflateTransformer::Flush`: the pieces that come out for each of them, and at last those of the end. -/
def pieces : (chunks : List ByteArray) → Zlib.Stream → List (List ByteArray)
  | [], s =>
    let bytes := s.finish
    [buffers bytes bytes.size 0]
  | chunk :: chunks, s =>
    let (bytes, s) := s.write chunk
    buffers bytes bytes.size 0 :: pieces chunks s

/-- spec 062 FR17: what `CompressionStream` gives for the chunks that a page writes: the pieces for each chunk, and those for the end. -/
def compress (format : StreamFormat) (chunks : List ByteArray) : List (List ByteArray) := pieces chunks (start format)

end Chromium

end Compression.Encoders
