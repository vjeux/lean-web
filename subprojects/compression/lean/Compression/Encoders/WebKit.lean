import Compression.Encoders.Zlib.Stream

/-!
# `CompressionStream` in WebKit

`CompressionStreamEncoder.cpp` and `ZStream.cpp` of the pinned WebKit: each chunk that a page writes goes to zlib with the level 5, a window of 32 KiB, a memory level of 8 and the default strategy, and what comes out for it is one
piece, however large it is. The zlib is that of the system for which the pinned WebKit is built, Ubuntu's 1.3.

What a stream pins (spec 062 FR17): zlib 1.3 with Ubuntu's changes, of which none is about `deflate`; the level 5; a window of 15 bits; the memory level 8; `Z_DEFAULT_STRATEGY`; the header of gzip without flags, with an MTIME of 0, an
XFL of 0 and an OS of 3; and rooms for the output that begin as large as the chunk, or with 16,384 bytes, and double. The bytes depend on the chunks, as in Chromium.

It follows these files of WebKit, at the commit that `external.toml` has:
<https://github.com/WebKit/WebKit/blob/d90afc05b2e541c8ea55c2e74e6a71e940c34a6c/Source/WebCore/Modules/compression/CompressionStreamEncoder.cpp>,
<https://github.com/WebKit/WebKit/blob/d90afc05b2e541c8ea55c2e74e6a71e940c34a6c/Source/WebCore/Modules/compression/ZStream.cpp>.
-/

namespace Compression.Encoders.WebKit

/-- `configuration_table[5]`, and `INSERT_STRING` with three bytes. -/
def config : Zlib.Config := { good := 8, lazy := 16, nice := 32, chain := 32, hash := .three }

/-- The format with a name. The page's script makes small letters of it first (`initializeCompressionStream`), which the standard does not say; `brotli` is there only on Apple's systems. -/
def named (name : String) : Option StreamFormat := StreamFormat.named name.toLower

/-- `CompressionStreamEncoder::create`, with `ZStream::initializeIfNecessary`. -/
def start (format : StreamFormat) : Zlib.Stream := { format, level := 5, config, endsAtOnce := false }

/-- `startingAllocationSize` -/
def leastRoom : Nat := 16384
/-- `maxAllocationSize` -/
def mostRoom : Nat := 1073741824

/-- The loop of `CompressionStreamEncoder::compressZlib`: `deflate` with ever larger rooms for the output, until all of the input has been read, and at the end until all of the stream has come out (`didDeflateFinish`). What was given is
one piece. When a room is full and the input has been read, what is left waits for the next chunk. -/
def compressZlib (s : Zlib.Stream) (input : ByteArray) (isLast : Bool) (pos room : Nat) (out : ByteArray) : ByteArray × Zlib.Stream :=
  let before := s.left input pos
  let { stream := s, pos, says } := s.deflate input pos isLast room
  let out := out ++ s.state.given
  if input.size ≤ pos && (!isLast || says = .streamEnd) then (out, s)
  else if _h : Zlib.IsLess (s.left input pos) before then compressZlib s input isLast pos (if room < mostRoom then 2 * room else room) out
  else (out, s)
termination_by s.left input pos
decreasing_by exact _h

/-- `CompressionStreamEncoder::encode` and `flush`: a piece, unless it is empty. -/
def encode (s : Zlib.Stream) (input : ByteArray) (isLast : Bool) : List ByteArray × Zlib.Stream :=
  let (bytes, s) := compressZlib s input isLast 0 (max input.size leastRoom) .empty
  (if bytes.isEmpty then [] else [bytes], s)

/-- What comes out for each chunk, and at last for the end. -/
def pieces : (chunks : List ByteArray) → Zlib.Stream → List (List ByteArray)
  | [], s => [(encode s .empty true).1]
  | chunk :: chunks, s =>
    let (own, s) := encode s chunk false
    own :: pieces chunks s

/-- spec 062 FR17: what `CompressionStream` gives for the chunks that a page writes: the piece for each chunk, if there is one, and that for the end. -/
def compress (format : StreamFormat) (chunks : List ByteArray) : List (List ByteArray) := pieces chunks (start format)

end Compression.Encoders.WebKit
