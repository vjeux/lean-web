import Compression.Decoders.FirefoxBrotli
import Compression.Encoders.ChromiumTest
import Compression.Encoders.Firefox

/-!
# Tests of what `DecompressionStream("brotli")` gives in Firefox

What is expected here was written by the pinned decoder of Brotli in Firefox's copy, compiled, in the loop of `BrotliDecompressionStreamAlgorithms::Decompress`. `cargo xtask differential compression/firefox`
holds the browser itself to these functions, with streams that nobody wrote.

The small streams have one meta-block of `MLEN` bytes with a window of 16 bits, one literal `a`, and one command of the insert-and-copy code `code`, whose lengths are 1 and 2 for the code 8, 2 and 2 for 16, 3 and 2 for 24, 0 and 2 for 0, and
22 and 2 for 480.
-/

namespace Compression.Decoders.FirefoxBrotliTest

open Firefox (decompressBrotli)

/-- What a stream gives when it comes in chunks of `cut` bytes: the sizes of the pieces of each chunk, and the message if it fails. -/
def shown (stream : ByteArray) (cut : Nat) : List (List Nat) × Option String :=
  let chunks := (List.range ((stream.size + cut - 1) / cut)).map fun i => stream.extract (cut * i) (cut * (i + 1))
  let given := decompressBrotli chunks
  (given.map (·.pieces.map (·.size)), given.getLast?.bind (·.failed))

/-- The small stream with `MLEN` of 1 and the code 16, with 2 and 24, with 1 and 480, and with 1 and 0. -/
def small (name : String) : ByteArray := (hex? name).getD .empty

/-- spec 062 FR5: each chunk gives all that it decodes to, and the end nothing; a stream that isn't done at the end fails then, whatever it gave. -/
def pieces_come_with_their_chunk : Bool :=
  let one := (hex? "0000000044582010000000000000000000").getD .empty
  let words := (hex? "1b1600f88d946ede445586966c206f214f1ce038").getD .empty
  shown one one.size == ([[1], []], some "The input is ended without reaching the stream end") &&
  shown one 7 == ([[], [1], [], []], some "The input is ended without reaching the stream end") &&
  (shown words 1).1.flatten == [1, 22] && shown words words.size == ([[23], []], none)

#guard pieces_come_with_their_chunk

/-- spec 062 FR5: 40,000 bytes come out in pieces of 16,384 bytes and one with the rest, with the chunk that has what they decode to. -/
def full_rooms_give_more_pieces : Bool :=
  let stream := Encoders.Firefox.compressBrotli [Encoders.ChromiumTest.noise] |>.flatten.foldl (· ++ ·) .empty
  shown stream stream.size == ([[16384, 16384, 7232], []], none)

#guard full_rooms_give_more_pieces

/-- spec 062 FR5: a command whose literals go beyond its meta-block is found at the end of the meta-block when all of them are there (`BLOCK_LENGTH_2`), and otherwise when the decoder gives out what it has, since its input ends
(`BLOCK_LENGTH_1`); and so is one that copies too much. Bytes behind the end of a stream, in its chunk or in another one, are an error of their own. -/
def errors_have_the_decoders_names : Bool :=
  let said (stream : ByteArray) (cut : Nat) := (shown stream cut).2
  let behind := ((hex? "1b1600f88d946ede445586966c206f214f1ce038010203").getD .empty)
  said (small "0000000044584010000000000000000000") 100 == some "Brotli decompression error: _ERROR_FORMAT_BLOCK_LENGTH_2" &&
  said (small "1000000044586010000000000000000000") 7 == some "Brotli decompression error: _ERROR_FORMAT_BLOCK_LENGTH_2" &&
  said (small "0000000044588017000000000000000000") 100 == some "Brotli decompression error: _ERROR_FORMAT_BLOCK_LENGTH_1" &&
  said (small "0000000044580010000000000000000000") 1 == some "Brotli decompression error: _ERROR_FORMAT_DICTIONARY" &&
  shown behind behind.size == ([[23]], some "Unexpected input after the end of stream") &&
  shown behind 1 == ([[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1], [22], []], some "Unexpected input after the end of stream")

#guard errors_have_the_decoders_names

end Compression.Decoders.FirefoxBrotliTest
