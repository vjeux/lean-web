import Compression.Encoders.ChromiumTest
import Compression.Encoders.WebKit

/-!
# Tests of what `CompressionStream` writes in WebKit

What is expected was written by the pinned zlib of Ubuntu, compiled from its sources, with the calls that WebKit makes. `cargo xtask differential compression/webkit` holds the browser itself to these functions, with texts that
nobody wrote.
-/

namespace Compression.Encoders.WebKitTest

open ChromiumTest (noise twice)

/-- What comes out for some chunks, as one. -/
def all (format : StreamFormat) (chunks : List ByteArray) : ByteArray := (WebKit.compress format chunks).flatten.foldl (· ++ ·) .empty

/-- spec 062 FR17: small texts are the same as in Chromium but for the header of zlib, which has the bits for the level 5. -/
def small_texts : Bool :=
  [("", "0300", "785e030000000001", "1f8b080000000000000303000000000000000000"), ("a", "4b0400", "785e4b040000620062", "1f8b08000000000000034b040043beb7e801000000"),
    ("aaaaaaaaaaaaaaaaaaaa", "4b4cc40400", "785e4b4cc404004fa60795", "1f8b08000000000000034b4cc40400ce8b6f2614000000"),
    ("hello hello hello hello", "cb48cdc9c957c8402701", "785ecb48cdc9c957c8402701680308b1", "1f8b0800000000000003cb48cdc9c957c8402701e3513d8d17000000")].all
    fun (text, raw, zlib, gzip) =>
      [(StreamFormat.deflateRaw, raw), (.deflate, zlib), (.gzip, gzip)].all fun (format, bytes) => hex? bytes == some (all format [text.toUTF8])

#guard small_texts

/-- spec 062 FR17: what comes out for a chunk is one piece, if anything does. There is room for as many bytes as the chunk has, or for 16,384, and for twice as many in another call, which there is only while the input isn't read whole:
what is written beyond a full room comes with the next chunk. -/
def pieces_come_with_their_chunk : Bool :=
  let sizes (format : StreamFormat) (chunks : List ByteArray) := (WebKit.compress format chunks).map (·.map (·.size))
  let parts := [noise.extract 0 10000, .empty, noise.extract 10000 40000]
  sizes .deflateRaw parts == [[], [], [30000], [10015]] && sizes .deflate parts == [[2], [], [30000], [10019]] &&
  sizes .gzip parts == [[10], [], [30000], [10023]] && sizes .deflateRaw [] == [[2]] &&
  sizes .deflateRaw [noise.extract 0 10000, noise.extract 10000 17000, noise.extract 17000 18000, noise.extract 18000 19000, noise.extract 19000 40000] ==
    [[], [16384], [12], [], [16390], [7229]] &&
  let d := Gzip.decode (all .gzip parts)
  d.output == noise && d.ended == .done

#guard pieces_come_with_their_chunk

/-- spec 062 FR17: here too the bytes depend on where a chunk ends (`ChromiumTest.bytes_depend_on_the_chunks`). -/
def bytes_depend_on_the_chunks : Bool :=
  let (whole, cut) := (all .deflateRaw [twice], all .deflateRaw [twice.extract 0 65535, twice.extract 65535 65600])
  whole != cut && [whole, cut].all fun stream => let d := Deflate.decode stream; d.output == twice && d.ended == .done && d.used == stream.size

#guard bytes_depend_on_the_chunks

/-- spec 062 FR17: a page can write the name of a format in large letters, which no other browser takes. -/
theorem formats_have_their_names :
    ["GZip", "deflate", "Deflate-Raw", "brotli", ""].map WebKit.named = [some .gzip, some .deflate, some .deflateRaw, none, none] := by
  decide +kernel

end Compression.Encoders.WebKitTest
