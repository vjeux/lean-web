import Compression.Encoders.ChromiumTest
import Compression.Encoders.Firefox

/-!
# Tests of what `CompressionStream` writes in Firefox, in zlib's formats

What is expected was written by the pinned zlib-rs, compiled from its sources, with the calls that Firefox makes. `cargo xtask differential compression/firefox` holds the browser itself to these functions, with texts that nobody wrote.
-/

namespace Compression.Encoders.FirefoxTest

open ChromiumTest (noise twice)

/-- What comes out for some chunks, as one. -/
def all (format : StreamFormat) (chunks : List ByteArray) : ByteArray := (Firefox.compress format chunks).flatten.foldl (· ++ ·) .empty

/-- spec 062 FR17: small texts are the same as in Chromium, with their headers. -/
def small_texts : Bool :=
  [("", "0300", "789c030000000001", "1f8b080000000000000303000000000000000000"), ("a", "4b0400", "789c4b040000620062", "1f8b08000000000000034b040043beb7e801000000"),
    ("aaaaaaaaaaaaaaaaaaaa", "4b4cc40400", "789c4b4cc404004fa60795", "1f8b08000000000000034b4cc40400ce8b6f2614000000"),
    ("hello hello hello hello", "cb48cdc9c957c8402701", "789ccb48cdc9c957c8402701680308b1", "1f8b0800000000000003cb48cdc9c957c8402701e3513d8d17000000")].all
    fun (text, raw, zlib, gzip) =>
      [(StreamFormat.deflateRaw, raw), (.deflate, zlib), (.gzip, gzip)].all fun (format, bytes) => hex? bytes == some (all format [text.toUTF8])

#guard small_texts

/-- What `deflate_medium` finds in a text that is shorter than a block, with an input that ends there. -/
def found (text : ByteArray) : Array Deflate.Symbol :=
  let start := (Firefox.start .deflateRaw).state
  (Zlib.medium Firefox.config text true (259 * text.size + 259) 0 { start with room := 1 } {}).2.symbols

/-- A text with enough behind it that the second match is looked for: 262 times `z`, which are one of them, a copy of 258, and three more. -/
def behind (text : String) : ByteArray := text.toUTF8 ++ ⟨.replicate 262 122⟩

/-- spec 062 FR17: the second match goes to the left. In the first text `dddd` has a match for its first four letters one byte back, and `bbdd` one that begins 7 letters before: with all of the first match but one letter it is 7 letters long, and that letter is
written as it is. When none is left, nothing is written for the first match: that is so for the last 50 of 180 bytes here, of which 130 come again before. -/
def second_matches_take_the_first : Bool :=
  let end_ : List Deflate.Symbol := [.literal 122, .copy 258 1, .literal 122, .literal 122, .literal 122]
  let letters (s : String) : List Deflate.Symbol := s.toUTF8.toList.map .literal
  (found (behind "dadddbbdddddbbdd")).toList == letters "dadddbbdd" ++ [.copy 7 7] ++ end_ && (found (behind "bbbababbbabbbabb")).toList == letters "bbbababb" ++ [.copy 8 4] ++ end_ &&
  all .deflateRaw [behind "dadddbbdddddbbdd"] == hex "4b494c4949494a4a49815255a3a0aaaa0a00" &&
  let again := noise.extract 5000 5010 ++ noise.extract 0 180 ++ noise.extract 0 130 ++ noise.extract 1000 1040 ++ noise.extract 0 180 ++ noise.extract 2000 2300
  (found again).toList.filter (· matches .copy ..) == [.copy 130 180, .copy 180 350] && (all .deflateRaw [again]).size == 564 && Crc32.of (all .deflateRaw [again]) == 513562731

#guard second_matches_take_the_first

/-- spec 062 FR17: what comes out for each chunk, in pieces of 16,384 bytes and a last one with the rest. -/
def pieces_come_with_their_chunk : Bool :=
  let sizes (format : StreamFormat) (chunks : List ByteArray) := (Firefox.compress format chunks).map (·.map (·.size))
  let parts := [noise.extract 0 10000, .empty, noise.extract 10000 40000]
  sizes .deflateRaw parts == [[], [], [16384, 16384, 8], [7239]] && sizes .deflate parts == [[2], [], [16384, 16384, 8], [7243]] &&
  sizes .gzip parts == [[10], [], [16384, 16384, 8], [7247]] && sizes .deflateRaw [] == [[2]] &&
  let d := Gzip.decode (all .gzip parts)
  d.output == noise && d.ended == .done

#guard pieces_come_with_their_chunk

/-- spec 062 FR17: here too the bytes depend on where a chunk ends (`ChromiumTest.bytes_depend_on_the_chunks`), and they are not those of Chromium. -/
def bytes_depend_on_the_chunks : Bool :=
  let (first, second) := (twice.extract 0 65535, twice.extract 65535 65600)
  let (whole, cut) := (all .deflateRaw [twice], all .deflateRaw [first, second])
  whole.size == 97 && cut.size == 98 && whole != ChromiumTest.all .deflateRaw [twice] &&
  [whole, cut].all fun stream => let d := Deflate.decode stream; d.output == twice && d.ended == .done && d.used == stream.size

#guard bytes_depend_on_the_chunks

end Compression.Encoders.FirefoxTest
