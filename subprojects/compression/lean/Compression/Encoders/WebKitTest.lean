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

/-- spec 062 FR17: streams of the pinned zlib of Ubuntu for texts that nobody wrote, each with where the first of two chunks ends, or 0 for a text in one chunk: each decodes, and what it decodes to is compressed to the same bytes. They are the shortest of some thousands that together
tell the most single changes of the encoder from it (`cargo xtask mutate`). -/
def streams_come_back_as_they_were : Bool :=
  let streams := [
    ("9393030200", 0), ("2b2a028283c72a51815725250000", 0), ("011100eefff09f9898e282bae4b8b0f09f9888d0acf0", 0), ("15c7c10d00000c82c0fd771059b5f67124501a5bf03990bdebfe00", 0),
    ("abac1ccce0e38699401237fe0502d83422832e24f6cc4a7a6bc70200", 0), ("6b6e6a6a06a1e68686e6a6c6e6864620a70122d6d80ce402119068440000", 0),
    ("7bf5ea3504bc7af51a044134840de2a23060926001a862b8d06b8882d7700d2019903600", 0), ("bbb01b0fb80e87307427b61c088052f3f1e98301edff058494ec9e623d158aa923b61b00", 0),
    ("bb75f3d6cd33ef59e8090e5dff04422c2c3ffffcc5aee2cecd5b77eedcc1a2c07639929a9bb76fdfbe89a61300", 0),
    ("1d8b471100301002fdab5b8aa170011e94016ad4b8399711a7ea640c484a2d7753bb8d5ec38f2cb8a33328d9ef01", 0),
    ("0b0b4303c7efa18ba082c4e089701209b8f7233094b111cec60410fd724f400c1802c3d05088821a300e0d0b090b0d0d0d0901e3106c2601c19d8928aea18e0b01", 0),
    ("5d49cb09803014bbb8a76b3889d0e47d72741b8f5dc7579116cc8790445ad8ef6be6603f16de5efc9ee1fed3764e9b325d1915c6f09007d9a2e646b03a1ca2010f", 0),
    ("654f490e00210cfaff8fe1365a16d34cd59a904281e029dcd277fa1cc1d4cf006a991e860983ea0915db0a16352e7eab22a3121b6b012b2b6fff1dcb93751aece1e822ae19bc244908a54aabc17b3f", 0),
    ("0dc6bd0980301404e0d9f3228a5869a38544502b0b41828180dac4016e86470670040feee7535baa1c694b273c2eec2a2147a3423cdf34ac2a3782da821ed5360ce53061e61bb6555bbd3516b24b9e2be8e172fc01", 0),
    ("edd8410e80200c04c0b71605118882c0ffd5ab3456e2c9b8736cf703bb443d56a35588524ae4f358dbabb236b5d72b539c1ee612f8ef94ab8b8aff71920ddb62a414000000000000c0af1cfddfd3fb0580edffcfeaffe97e02a0fe15e04333c00e", 469),
    ("edd8b10e80300845d16fa5b435b135d21afe5f8d2ec674318ef74c0418581f220fada422623ab98cf4166a72ade616b6f89eebdaecddfd20664f53d1f1250000000000e0a3eb03301a1ed1ff2efb3c87c5b53e177e0bffa7987d07", 0),
    ("edc5c109c0201000b0594fe12a28b505ddbfeed1e4938888a7ed99e7e8bd9655c7287505000000000000000000000000000000000000000000000000000000000000003ff15eabb4f3d3f6cc3dee9119bdd7b23e", 11057)]
  streams.all fun (digits, cut) => (hex? digits).any fun stream =>
    let d := Deflate.decode stream
    d.ended == .done && d.used == stream.size && all .deflateRaw (if cut = 0 then [d.output] else [d.output.extract 0 cut, d.output.extract cut d.output.size]) == stream

#guard streams_come_back_as_they_were

/-- spec 062 FR17: noise that is stored, as five bytes more than it has: 16,383 bytes don't fit into the first room with them, so `deflate` is called again with twice as much room, and what it gives then comes behind. -/
def a_room_that_is_full : Bool :=
  let text : ByteArray := ((List.range 16383).foldl (fun (all, x) _ => let x := x * 48271 % 2147483647; (all.push (x / 256).toUInt8, x)) (ByteArray.empty, 1)).1
  let given := WebKit.compress .deflateRaw [text]
  given.map (·.map (·.size)) == [[], [16388]] && Adler32.of (given.flatten.foldl (· ++ ·) .empty) == 170838177

#guard a_room_that_is_full

/-- spec 062 FR17: a page can write the name of a format in large letters, which no other browser takes. -/
theorem formats_have_their_names :
    ["GZip", "deflate", "Deflate-Raw", "brotli", ""].map WebKit.named = [some .gzip, some .deflate, some .deflateRaw, none, none] := by
  decide +kernel

end Compression.Encoders.WebKitTest
