import Compression.Encoders.Chromium
import Compression.Gzip
import Compression.Test
import Compression.Zlib

/-!
# Tests of what `CompressionStream` writes in Chromium

What is expected was written by the pinned copy of zlib of Chromium, compiled from its sources. `cargo xtask differential compression/chromium` holds the browser itself to these functions, with texts that nobody wrote.
-/

namespace Compression.Encoders.ChromiumTest

/-- What comes out for some chunks, as one. -/
def all (format : StreamFormat) (chunks : List ByteArray) : ByteArray := (Chromium.compress format chunks).flatten.foldl (· ++ ·) .empty

/-- spec 062 FR17: nothing at all, a byte, and copies that begin one byte back and six, in each format, with its header, its checksum and how many bytes there were. A copy can go on over what it writes. -/
def small_texts : Bool :=
  [("", "0300", "789c030000000001", "1f8b080000000000000303000000000000000000"),
    ("a", "4b0400", "789c4b040000620062", "1f8b08000000000000034b040043beb7e801000000"),
    ("aaaaaaaaaaaaaaaaaaaa", "4b4cc40400", "789c4b4cc404004fa60795", "1f8b08000000000000034b4cc40400ce8b6f2614000000"),
    ("hello hello hello hello", "cb48cdc9c957c8402701", "789ccb48cdc9c957c8402701680308b1", "1f8b0800000000000003cb48cdc9c957c8402701e3513d8d17000000")].all
    fun (text, raw, zlib, gzip) =>
      [(StreamFormat.deflateRaw, raw), (.deflate, zlib), (.gzip, gzip)].all fun (format, bytes) => hex? bytes == some (all format [text.toUTF8])

#guard small_texts

/-- 65,600 bytes, all 0 but for ten in the middle and the same ten again as the window becomes full. -/
def twice : ByteArray :=
  let ten : ByteArray := ⟨(Array.range 10).map (·.toUInt8 + 1)⟩
  let zeros (count : Nat) : ByteArray := ⟨.replicate count 0⟩
  zeros 32768 ++ ten ++ zeros (65274 - 32778) ++ ten ++ zeros (65600 - 65284)

/-- spec 062 FR17: the bytes depend on where a chunk ends. The window slides when it is almost full, and then no copy can begin at its first byte: with all of the input at once that is so for the ten bytes that come
again, and with one that ends a byte earlier the window is not full yet when they do. Both decode to the same. -/
def bytes_depend_on_the_chunks : Bool :=
  let (first, second) := (twice.extract 0 65535, twice.extract 65535 65600)
  let (whole, cut) := (all .deflateRaw [twice], all .deflateRaw [first, second])
  whole.size == 99 && cut.size == 99 && whole.extract 0 8 == hex "eddd471100300cc0" && cut.extract 0 8 == hex "eddd490d002010c0" &&
  all .deflateRaw [twice.extract 0 65536, twice.extract 65536 65600] == whole &&
  [whole, cut].all fun stream => let d := Deflate.decode stream; d.output == twice && d.ended == .done && d.used == stream.size

#guard bytes_depend_on_the_chunks

/-- 40,000 bytes that cannot be made smaller, by the generator of Park and Miller. -/
def noise : ByteArray :=
  ((List.range 40000).foldl (fun (all, x) _ => let x := x * 48271 % 2147483647; (all.push (x / 256).toUInt8, x)) (ByteArray.empty, 1)).1

/-- spec 062 FR17: what comes out for each chunk, in pieces of 16,384 bytes and a last one with the rest. A block ends when it has 16,383 symbols, so for a chunk with fewer nothing comes out but the header of zlib or gzip.
What cannot be made smaller is stored, with five bytes more for each block. -/
def pieces_come_with_their_chunk : Bool :=
  let sizes (format : StreamFormat) (chunks : List ByteArray) := (Chromium.compress format chunks).map (·.map (·.size))
  let parts := [noise.extract 0 10000, .empty, noise.extract 10000 40000]
  sizes .deflateRaw parts == [[], [], [16384, 16384, 8], [7239]] && sizes .deflate parts == [[2], [], [16384, 16384, 8], [7243]] &&
  sizes .gzip parts == [[10], [], [16384, 16384, 8], [7247]] && sizes .deflateRaw [] == [[2]] &&
  let d := Gzip.decode (all .gzip parts)
  d.output == noise && d.ended == .done

#guard pieces_come_with_their_chunk

/-- spec 062 FR17: a name that is none is an error, and a name counts as it is written. -/
theorem formats_have_their_names :
    ["gzip", "deflate", "deflate-raw", "br", "Gzip", ""].map StreamFormat.named = [some .gzip, some .deflate, some .deflateRaw, none, none, none] := rfl

end Compression.Encoders.ChromiumTest
