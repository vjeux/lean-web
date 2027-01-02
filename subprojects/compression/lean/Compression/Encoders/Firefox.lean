/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox-compression/162.0.2/LICENSE.md`. -/
import Compression.Encoders.Brotli.Stream
import Compression.Encoders.Chromium

/-!
# `CompressionStream` in Firefox

`FormatZlib.cpp`, `FormatBrotli.cpp` and `CompressionStream.cpp` of the pinned Firefox. For a format of zlib, each chunk that a page writes goes to zlib-rs with its default level, which is 6, a window of 32 KiB, a memory level of 8 and the default strategy, and what comes out are
pieces of up to 16,384 bytes. The loop is the one of Chromium (`Chromium.deflate`): it ends when a buffer isn't full.

What a stream pins (spec 062 FR17): zlib-rs as Firefox has it in the pinned version; the level 6, for which it has `deflate_medium`; a window of 15 bits; the memory level 8; `Z_DEFAULT_STRATEGY`; the header of gzip without flags, with an
MTIME of 0, an XFL of 0 and an OS of 3; and buffers of 16,384 bytes. The bytes depend on the chunks.

For `brotli` the chunks go to its copy of Brotli without any parameter being set, and the pieces have up to 16,384 bytes too. What that pins: Brotli as Firefox has it in the pinned version; its default quality, which is 11; a window of 22 bits;
blocks of 2¹⁸ bytes, and meta-blocks of 2²³ at most; the mode for anything; no large window, no dictionary but its own; and buffers of 16,384 bytes. Nothing comes out before a meta-block ends, so the chunks make no difference to the bytes, but for
where they end: the last block isn't looked at again when it was just full (`Compression.Encoders.Brotli.Stream`).

It follows these files of Firefox, at the commit that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/dom/compression/CompressionStream.cpp>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/dom/compression/FormatBrotli.cpp>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/dom/compression/FormatZlib.cpp>.
-/

namespace Compression.Encoders.Firefox

/-- `CONFIGURATION_TABLE[6]`, and `StandardHashCalc`. -/
def config : Zlib.Config := { good := 8, lazy := 16, nice := 128, chain := 128, hash := .rust, isMedium := true }

/-- `ZLibCompressionStreamAlgorithms::Create` and `Init`, with `init` of zlib-rs. -/
def start (format : StreamFormat) : Zlib.Stream := { format, level := 6, config, endsAtOnce := false }

/-- spec 062 FR17: what `CompressionStream` gives for the chunks that a page writes, in zlib's formats: the pieces for each chunk, and those for the end. -/
def compress (format : StreamFormat) (chunks : List ByteArray) : List (List ByteArray) := Chromium.pieces chunks (start format)

/-! ## Brotli -/

/-- What goes out in buffers of `CompressionStreamAlgorithms::kBufferSize`, 16,384 bytes: the loop of `BrotliCompressionStreamAlgorithms::Compress`, which ends when `BrotliEncoderHasMoreOutput` says that nothing is left. Empty ones are no pieces. -/
def inBuffers (bytes : ByteArray) : List ByteArray := (List.range ((bytes.size + 16383) / 16384)).map fun i => bytes.extract (16384 * i) (16384 * (i + 1))

/-- What the encoder knows of its dictionary, which is made once. -/
def dictionary : Thunk Brotli.Dictionary := Thunk.mk fun _ => Brotli.Dictionary.make

/-- The pieces for each chunk, and for the end, where `intoBrotliOp` gives `BROTLI_OPERATION_FINISH`. -/
def brotliPieces (d : Brotli.Dictionary) : (chunks : List ByteArray) → Brotli.Stream → List (List ByteArray)
  | [], s => [inBuffers (s.finish d)]
  | chunk :: chunks, s =>
    let (out, s) := s.write d chunk
    inBuffers out :: brotliPieces d chunks s

/-- spec 062 FR17: what `CompressionStream("brotli")` gives for the chunks that a page writes: the pieces for each chunk, and those for the end. -/
def compressBrotli (chunks : List ByteArray) : List (List ByteArray) := brotliPieces dictionary.get chunks {}

end Compression.Encoders.Firefox
