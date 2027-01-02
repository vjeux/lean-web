import Compression.Encoders.Chromium
import Compression.Encoders.WebKit

/-!
# zlib's `deflate`, one call at a time

What a call gives with the room that it has, how much of the input it has read, and what it says. Expected is what the copy of zlib in the pinned Chromium gave for the level 6, and that of Ubuntu, which the pinned WebKit calls, for the level 5, each
compiled from its sources and called in the same way. All 60,000 rows of calls that were asked for gave the same, and zlib-rs as Firefox has it agreed for those without a header and with zlib's.
-/

namespace Compression.Encoders.Zlib.StreamTest

/-- What some calls give, one after the other: up to where there is input, whether it is the last, and how much room there is. -/
def called (s : Stream) (input : ByteArray) (calls : List (Nat × Bool × Nat)) : List (ByteArray × Nat × Returned) :=
  (calls.foldl (init := (s, 0, [])) fun (s, pos, all) (upTo, isLast, room) =>
    let c := s.deflate (input.extract 0 upTo) pos isLast room
    (c.stream, c.pos, (c.stream.state.given, c.pos, c.says) :: all)).2.2.reverse

def bytes (digits : String) : ByteArray := (hex? digits).getD .empty

/-- spec 062 FR17: calls without anything to do, with room for one byte, when the stream ends, and behind its end. -/
def calls_one_by_one : Bool :=
  let holds (s : Stream) (input : String) (calls : List (Nat × Bool × Nat)) (expected : List (String × Nat × Returned)) : Bool :=
    called s (bytes input) calls == expected.map fun (given, pos, says) => (bytes given, pos, says)
  holds (WebKit.start .deflateRaw) "c3" [(0, false, 4), (0, false, 1), (1, true, 3), (1, true, 202), (1, true, 2)] [("", 0, .ok), ("", 0, .bufError), ("3b0c00", 1, .ok), ("", 1, .streamEnd), ("", 1, .streamEnd)] &&
    holds (WebKit.start .deflate) "4e" [(1, false, 2), (1, false, 2), (1, true, 3), (1, true, 202), (1, true, 2)] [("785e", 1, .ok), ("", 1, .ok), ("f30300", 1, .ok), ("004f004f", 1, .streamEnd), ("", 1, .streamEnd)] &&
    holds (Chromium.start .deflateRaw) "" [(0, true, 1), (0, true, 1), (0, true, 3), (0, true, 200)] [("03", 0, .ok), ("00", 0, .ok), ("", 0, .streamEnd), ("", 0, .streamEnd)] &&
    holds (Chromium.start .deflateRaw) "" [(0, true, 2), (0, true, 4)] [("0300", 0, .streamEnd), ("", 0, .streamEnd)] &&
    holds (WebKit.start .deflateRaw) "f6a5" [(0, false, 3), (2, true, 1), (2, true, 3), (2, true, 204), (2, true, 2)] [("", 0, .ok), ("fb", 2, .ok), ("b61400", 2, .ok), ("", 2, .streamEnd), ("", 2, .streamEnd)]

#guard calls_one_by_one

/-- spec 062 FR17: what stands before the blocks (RFC 1950 §2.2, RFC 1952 §2.3.1) for each level: FLEVEL with the check bits, and XFL, which is 2 for the best compression and 4 for the fastest one; and behind them the checksum and ISIZE, every byte of them. -/
def headers_of_all_levels : Bool :=
  let digits (format : StreamFormat) := (List.range 10).map fun level => (headerOf level format)
  digits .deflate == ["7801", "7801", "785e", "785e", "785e", "785e", "789c", "78da", "78da", "78da"].map bytes &&
    digits .gzip == (["04", "04", "00", "00", "00", "00", "00", "00", "00", "02"].map fun xfl => bytes ("1f8b080000000000" ++ xfl ++ "03")) && (digits .deflateRaw).all (·.isEmpty) &&
    trailerOf 0x12345678 0 .deflate == bytes "12345678" && trailerOf 0x12345678 0x01020304 .gzip == bytes "7856341204030201"

#guard headers_of_all_levels

/-- spec 062 FR17: the hash of four bytes, as `insert_string` of the pinned Chromium's zlib and `hash_calc` of zlib-rs in the pinned Firefox gave it. Two of the strings are at the border of one of Chromium's: the bits below are all 0 there, or nearly all 1. -/
def hashes_of_four_bytes : Bool :=
  [(#[84, 105, 109, 101], 11087, some 20602), (#[0, 0, 0, 0], 1, some 0), (#[255, 255, 255, 255], 0, some 25032), (#[9, 191, 74, 220], 23203, some 15592), (#[97, 98, 99, 100], 9415, some 25357), (#[255, 255, 120, 10], 19345, none),
    (#[203, 7, 241, 0], 10034, none), (#[229, 3, 181, 5], 31073, none), (#[202, 171, 180, 3], 28148, none)].all fun (b, chromium, rust) => hashAt .chromium ⟨b⟩ 0 == chromium && rust.all (hashAt .rust ⟨b⟩ 0 == ·)

#guard hashes_of_four_bytes

end Compression.Encoders.Zlib.StreamTest
