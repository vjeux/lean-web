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

/-- The sizes of what comes out for each chunk of a stream that is cut at some places, and what is wrong, in the words of zlib; `behind` and `early` are bytes behind the end, and an end that isn't there. -/
def cutAt (format : Encoders.StreamFormat) (stream : ByteArray) (cuts : List Nat) : List (List Nat) × String :=
  let chunks := ((0 :: cuts).zip (cuts ++ [stream.size])).map fun (start, stop) => stream.extract start stop
  let (sizes, error) := shown (Firefox.decompress format chunks)
  (sizes, match error with
    | some "Unexpected input after the end of stream" => "behind"
    | some "The input is ended without reaching the stream end" => "early"
    | some message => (message.splitOn ": ").getLastD ""
    | none => "")

/-- spec 062 FR5: streams with something wrong, as zlib-rs in the pinned Firefox reads them, compiled, in the loop of `ZLibDecompressionStreamAlgorithms::Decompress`. Most are about where its fast loop begins and ends: 15 bytes of input behind the beginning of
an element and room for 260 bytes, literals whose codes have up to 10 bits, and an element that was begun in the chunk before. They are the shortest of some hundred thousand that tell single changes of the functions here from them
(`cargo xtask mutate`), and all others agreed as well. -/
def streams_with_something_wrong : Bool :=
  let all : List (String × List Nat × List (List Nat) × String) := [
    ("eb25000000", [], [[32]], "behind"),
    ("4b4c1c05a369341a0243200400000000000000", [], [[]], "repeated call with bad state"),
    ("cb640066db5500000000000000941c0088000073", [4], [[2], []], "invalid distance too far back"),
    ("6bcabd14b50b0eca494b816c24128989107e39506a00", [], [[]], "invalid distance too far back"),
    ("edfd01902449922449020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404b5205030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
      00000000000000000000000000000000000000000000582b00003800000000000000000000220000000020000000000000000000fcefbfbfdf070000001500d21400000080", [], [[]], "repeated call with bad state")]
  -- A stored block that leaves room for 285 or 282 bytes, and behind it a block with its own codes.
  let long := [
    (16099, "edfd0190244992244902000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080b2270200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
      000000000000000000000000000000000000000000000000000000180500000800000000000000000040220000000000000000000000000000fe73c4ef012dab001400661c00009b0013b7ad000000", "repeated call with bad state"),
    (16102, "edfd0190244992244902000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040925b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\
      000000000000000000000000000000000000000000000000000000542900003000000000000000000080200000000000000000000000000000febedf3700b5000000cd00000000000019ff0000c250", "invalid distance too far back")]
  -- 954 bytes in zlib's format and their ADLER32, with cuts in the first code, and something wrong at the end.
  let zlib := "78010bb5dd7d27e4da898571b6bbb757dd12815320262a06f1fae1429f41d2c355e8772ac49f19c14b6d3bdd6ea1fa15140a9de690a040639b07a342f4e0fa86ac1155a9793021c57380218eea12741dd48f206c01f1b150f7cbf17e88eb91fd0364c3d20cc499df91d247d73f4c\
      c7a51d474d41580204e8432427ac822649b0f1bf2f3d310f2629012299048ad56dd145130e844b209b4992715834a2d9f0390e1261bf573cb7bd0537bb7ff50e0150cce1ca4d18860023da600af38f0fb139e750953d3439ce0d6d81941cc88995124f0100342213e3"
  (all.all fun (stream, cuts, sizes, error) => cutAt .deflateRaw ((hex? stream).getD .empty) cuts == (sizes, error)) &&
    (long.all fun (size, rest, error) =>
      let letters : ByteArray := ⟨(Array.range size).map fun i => (65 + i % 7).toUInt8⟩
      cutAt .deflateRaw (⟨#[0, size.toUInt8, (size / 256).toUInt8, (65535 - size).toUInt8, ((65535 - size) / 256).toUInt8]⟩ ++ letters ++ (hex? rest).getD .empty) [] == ([[]], error)) &&
    cutAt .deflate ((hex? zlib).getD .empty) [5, 6, 8, 199] == ([[2], [1], [2], [954], []], "repeated call with bad state")

#guard streams_with_something_wrong

end Compression.Decoders.FirefoxTest
