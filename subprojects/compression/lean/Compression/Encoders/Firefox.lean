/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox-compression/162.0.2/LICENSE.md`. -/
import Compression.Encoders.Chromium

/-!
# `CompressionStream` in Firefox

`FormatZlib.cpp` and `CompressionStream.cpp` of the pinned Firefox: each chunk that a page writes goes to zlib-rs with its default level, which is 6, a window of 32 KiB, a memory level of 8 and the default strategy, and what comes out are
pieces of up to 16,384 bytes. The loop is the one of Chromium (`Chromium.deflate`): it ends when a buffer isn't full.

What a stream pins (spec 062 FR17): zlib-rs as Firefox has it in the pinned version; the level 6, for which it has `deflate_medium`; a window of 15 bits; the memory level 8; `Z_DEFAULT_STRATEGY`; the header of gzip without flags, with an
MTIME of 0, an XFL of 0 and an OS of 3; and buffers of 16,384 bytes. The bytes depend on the chunks.
-/

namespace Compression.Encoders.Firefox

/-- `CONFIGURATION_TABLE[6]`, and `StandardHashCalc`. -/
def config : Zlib.Config := { good := 8, lazy := 16, nice := 128, chain := 128, hash := .rust, isMedium := true }

/-- `ZLibCompressionStreamAlgorithms::Create` and `Init`, with `init` of zlib-rs. -/
def start (format : StreamFormat) : Zlib.Stream := { format, level := 6, config, endsAtOnce := false }

/-- spec 062 FR17: what `CompressionStream` gives for the chunks that a page writes, but for the format `brotli`: the pieces for each chunk, and those for the end. -/
def compress (format : StreamFormat) (chunks : List ByteArray) : List (List ByteArray) := Chromium.pieces chunks (start format)

end Compression.Encoders.Firefox
