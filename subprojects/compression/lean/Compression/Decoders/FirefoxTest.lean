import Compression.Decoders.BrowsersTest
import Compression.Decoders.Firefox

/-!
# Tests of what `DecompressionStream` gives in Firefox, in zlib's formats

What is expected here was seen in the pinned Firefox, by the page of `cargo xtask differential compression/firefox`, which holds it to these functions also with streams that nobody wrote.
-/

namespace Compression.Decoders.FirefoxTest

open BrowsersTest (block shown)

def firefox (chunks : List ByteArray) : List (List Nat) × Option String := shown (Firefox.decompress .deflateRaw chunks)

/-- spec 062 FR5, FR12: a piece has 16,384 bytes at most, and each chunk gives what it decides. -/
def pieces_come_with_their_chunk : Bool :=
  let all := block 60000 false ++ block 20000 true
  let cut := [all.extract 0 100, all.extract 100 70100, all.extract 70100 all.size]
  firefox [all] == ([[16384, 16384, 16384, 16384, 14464], []], none) && firefox cut == ([[95], [16384, 16384, 16384, 16384, 4459], [9910], []], none) &&
  ((Firefox.decompress .deflateRaw cut).flatMap (·.pieces)).foldl (· ++ ·) .empty == (Deflate.decode all).output

#guard pieces_come_with_their_chunk

/-- spec 062 FR5: a stream that ends too early, and bytes behind its end, in the same chunk or in a later one. What the stream has given is not taken back. -/
def streams_end_where_their_input_does : Bool :=
  let zeros := Test.zeros
  let (early, behind) := (some "The input is ended without reaching the stream end", some "Unexpected input after the end of stream")
  firefox [zeros] == ([[16384, 3616], []], none) && firefox [zeros.extract 0 30] == ([[15224], []], early) && firefox [] == ([[]], early) &&
  firefox [zeros ++ ⟨#[1, 2, 3]⟩] == ([[16384, 3616]], behind) && firefox [zeros, .empty, ⟨#[1]⟩, ⟨#[2]⟩] == ([[16384, 3616], [], []], behind)

#guard streams_end_where_their_input_does

/-- spec 062 FR5: 80,000 bytes, and then a block of a type that is none. With the chunk in which the error is, all of its pieces are lost. -/
def errors_take_their_chunk_with_them : Bool :=
  let good := block 60000 false ++ block 20000 false
  let bad := some "The input data is corrupted: invalid block type"
  firefox [good ++ ⟨#[6]⟩] == ([[]], bad) && firefox [good, ⟨#[6]⟩] == ([[16384, 16384, 16384, 16384, 14464], []], bad)

#guard errors_take_their_chunk_with_them

/-- spec 062 FR5: the other formats, by what is wrong with their headers. -/
def headers_are_those_of_the_format : Bool :=
  let said (format : Encoders.StreamFormat) (chunk : ByteArray) := (shown (Firefox.decompress format [chunk])).2
  said .deflate ⟨#[0x79, 0x9c]⟩ == some "The input data is corrupted: incorrect header check" &&
  said .deflate ⟨#[0x78, 0xbb, 0, 0, 0, 1]⟩ == some "The stream needs a preset dictionary but such setup is unsupported" &&
  said .gzip ⟨#[0x1f, 0x8c]⟩ == some "The input data is corrupted: incorrect header check"

#guard headers_are_those_of_the_format

/-- spec 062 FR5: an error that the fast loop finds is told as one of a stream that is in a bad state. With the fixed codes these streams have "abc" and a copy of 3 bytes from 4 back. The loop begins with 15 bytes behind the first of them, and then all four
are read in it. Or it begins in the second chunk, but not with a copy whose length was read in the first one. -/
def errors_of_the_fast_loop_have_another_message : Bool :=
  let stream (behind : Nat) : ByteArray := Test.stream [(1, 1), (1, 2), (137, 8), (73, 8), (201, 8), (64, 7), (24, 5)] ++ ⟨.replicate behind 0⟩
  let said (chunks : List ByteArray) := (firefox chunks).2
  let own := some "The input data is corrupted: invalid distance too far back"
  let other := some "The input data is corrupted: repeated call with bad state"
  said [stream 0] == own && said [stream 13] == own && said [stream 14] == other && said [stream 15] == other &&
  said [(stream 13).extract 0 2, (stream 13).extract 2 18] == other && said [(stream 13).extract 0 4, (stream 13).extract 4 18] == own &&
  said [(stream 15).extract 0 4, (stream 15).extract 4 20] == other && said [(stream 15).extract 0 5, (stream 15).extract 5 20] == own

#guard errors_of_the_fast_loop_have_another_message

end Compression.Decoders.FirefoxTest
