import Compression.Decoders.Chromium
import Compression.Decoders.WebKit
import Compression.Test

/-!
# Tests of what `DecompressionStream` gives in Chromium and WebKit

What is expected here was seen in the pinned browsers, by the page of `cargo xtask differential compression/chromium` and `compression/webkit`, which holds them to these functions also with streams that nobody wrote.
-/

namespace Compression.Decoders.BrowsersTest

/-- The sizes of what comes out for each chunk, and what is said when the stream fails. -/
def shown (all : List Given) : List (List Nat) × Option String := (all.map (·.pieces.map (·.size)), all.getLast?.bind (·.failed))

def chromium (chunks : List ByteArray) : List (List Nat) × Option String := shown (Chromium.decompress .deflateRaw chunks)
def webkit (chunks : List ByteArray) : List (List Nat) × Option String := shown (WebKit.decompress .deflateRaw chunks)

/-- A stored block. -/
def block (size : Nat) (last : Bool) : ByteArray :=
  ⟨#[last.toUInt8, size.toUInt8, (size / 256).toUInt8, (65535 - size).toUInt8, ((65535 - size) / 256).toUInt8] ++ .replicate size 7⟩

/-- spec 062 FR5, FR12: 80,000 bytes in two stored blocks. Chromium gives 65,536 bytes at most in one piece, and WebKit all of a chunk. With cuts each chunk gives what it decides. -/
def pieces_come_with_their_chunk : Bool :=
  let all := block 60000 false ++ block 20000 true
  let cut := [all.extract 0 100, all.extract 100 70100, all.extract 70100 all.size]
  chromium [all] == ([[65536, 14464], []], none) && webkit [all] == ([[80000], []], none) &&
  chromium cut == ([[95], [65536, 4459], [9910], []], none) && webkit cut == ([[95], [69995], [9910], []], none) &&
  (Chromium.decompress .deflateRaw cut).flatMap (·.pieces) != [] &&
  ((WebKit.decompress .deflateRaw cut).flatMap (·.pieces)).foldl (· ++ ·) .empty == (Deflate.decode all).output

#guard pieces_come_with_their_chunk

/-- spec 062 FR5: a stream that ends too early, and bytes behind its end, in the same chunk or in a later one. What the stream has given is not taken back. -/
def streams_end_where_their_input_does : Bool :=
  let zeros := Test.zeros
  let junk := zeros ++ ⟨#[1, 2, 3]⟩
  chromium [zeros] == ([[20000], []], none) && webkit [zeros] == ([[20000], []], none) &&
  chromium [zeros.extract 0 30] == ([[15224], []], some "Compressed input was truncated.") &&
  webkit [zeros.extract 0 30] == ([[15224], []], some "Incomplete compressed input.") &&
  chromium [] == ([[]], some "Compressed input was truncated.") && webkit [] == ([[]], some "Incomplete compressed input.") &&
  chromium [junk] == ([[20000]], some "Junk found after end of compressed data.") && webkit [junk] == ([[20000]], some "Extra bytes past the end.") &&
  chromium [zeros, .empty, ⟨#[1]⟩, ⟨#[2]⟩] == ([[20000], [], []], some "Junk found after end of compressed data.") &&
  webkit [zeros, .empty, ⟨#[1]⟩, ⟨#[2]⟩] == ([[20000], [], []], some "Extra bytes past the end.") &&
  -- The last bit of this one is the first one of its last byte.
  webkit [(hex? "5b4c18b40000").getD .empty] == ([[36], []], none)

#guard streams_end_where_their_input_does

/-- spec 062 FR5: 80,000 bytes, and then a block of a type that is none. What the call of zlib has written that finds it is lost: in Chromium what is more than 65,536 bytes, and in WebKit all of the chunk, for all of it is one call there. In a
chunk by itself it takes nothing with it. Chromium says what zlib says. -/
def errors_take_their_call_with_them : Bool :=
  let good := block 60000 false ++ block 20000 false
  let bad := good ++ ⟨#[6]⟩
  chromium [bad] == ([[65536]], some "The compressed data was not valid: invalid block type.") && webkit [bad] == ([[]], some "Failed to Decode Data.") &&
  chromium [good, ⟨#[6]⟩] == ([[65536, 14464], []], some "The compressed data was not valid: invalid block type.") &&
  webkit [good, ⟨#[6]⟩] == ([[80000], []], some "Failed to Decode Data.")

#guard errors_take_their_call_with_them

/-- spec 062 FR5: the other formats, by what is wrong with their headers. A dictionary that is missing is an error without a message in zlib. -/
def headers_are_those_of_the_format : Bool :=
  let zlib (chunk : ByteArray) := (shown (Chromium.decompress .deflate [chunk])).2
  let gzip (chunk : ByteArray) := (shown (Chromium.decompress .gzip [chunk])).2
  zlib ⟨#[0x79, 0x9c]⟩ == some "The compressed data was not valid: incorrect header check." && zlib ⟨#[0x78, 0xbb, 0, 0, 0, 1]⟩ == some "The compressed data was not valid." &&
  gzip ⟨#[0x1f, 0x8c]⟩ == some "The compressed data was not valid: incorrect header check." &&
  gzip ⟨#[0x1f, 0x8b, 7, 0]⟩ == some "The compressed data was not valid: unknown compression method." &&
  gzip ⟨#[0x1f, 0x8b, 8, 0x80]⟩ == some "The compressed data was not valid: unknown header flags set."

#guard headers_are_those_of_the_format

/-- spec 062 FR12: a call of zlib with a room that is full reads what adds nothing behind it, and a copy waits for room before anybody knows that it goes back too far. Here three bytes come before it, one in each room. -/
def full_rooms_stop_a_call : Bool :=
  -- With the fixed codes: "abc", and a copy of 3 bytes from 4 bytes back.
  let stream := Test.stream [(1, 1), (1, 2), (137, 8), (73, 8), (201, 8), (64, 7), (24, 5)]
  let F := raw
  let first := F.inflate ((({ state := F.format.start } : Stream Deflate.State)).feed stream) false 3
  let second := F.inflate first.stream false 1
  first.written == "abc".toUTF8 && (first.says matches .ok) && first.stream.left == 0 && second.written.isEmpty && (second.says matches .error .distanceTooFar)

#guard full_rooms_stop_a_call

end Compression.Decoders.BrowsersTest
