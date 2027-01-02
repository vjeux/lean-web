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

/-- spec 062 FR17: streams of the pinned copy of zlib of Chromium for texts that nobody wrote, each with where the first of two chunks ends, or 0 for a text in one chunk: each decodes, and what it decodes to is compressed to the same bytes. They are the shortest of some thousands that together
tell the most single changes of the encoder from it (`cargo xtask mutate`). -/
def streams_come_back_as_they_were : Bool :=
  let streams := [
    ("5328c94855505028c9480500", 0), ("7bd4b4fbc22a10d06c6c6c6c0400", 0), ("2b2a2a2a2a3a78ac12157855520200", 0), ("53561e051480c5c4c38703ed56fa0200", 345),
    ("358bc10d00200c84567748601e634d79911c57a498c4109c15ec4f1653fa6298cb60ad5f", 0), ("abcc2ca92a2ccc4b2f028192aa4243380f46185615a24a1616e641c4c03a314149157d750000", 0),
    ("0b090a1e70703a058913121838804ea107e85007c1c0e0c0e0e0c0e0c0a0c060781484840421f0fd57dfe13810098ad723507070b049032e7b00", 0),
    ("0b0b4303c7efa18ba082c4e089701209b8f7233094b111cec6658adc13100386c0303414a2a0068c43c342c24243434342c038048793ee4c44710d755c0800", 0),
    ("758fd10d80400843b77310bf1cc2859ced75888b474b4e8d24470e684b919e0130b3c45da6216689d2d484a96601f72b00452ee1bfc11ad7e6d426bcc02c916db1d562bc8ec80233f25f448d8c39b19f872ffdd883b684d3aa5ba606", 0),
    ("9d91510ec3300843afbe63e2db4c0dcf3168fb6aa34a8180b18d4a25159f9eeb099dfb3cb94ea7c62dea66f9e1fcd493f7adcfa957309806180560d1ef217e1cc8c61c0c7a3eb14085d340330db40ecda2dd8306566cc2a80ca116b024ca0cb767e40853db44d724dba71a6645a6a22e9a42aafe746bece872369be140fd30aeab02ff7545787177bb8ba8865dcbafe5f6cbe57e01", 0),
    ("25cd416a02311487f1ab788511a29ec0dbb442c185bb4e62a12a56c12e62a1642c038a157510e58db6669139c0ff0c8f77801cc14ad7bf0fbe442995b49f3a0fb546abde544dd5a827d1d94c682fe4d9f4c395b567ed710a9e4d1a766c665845675f904b399472169dfdc01a6bd6db40f8617d88ce7e854b7476f1cf19366cfa425ec84767e7d5e0de1638e313399b144b36e963af7b3fea5fecd94cf05dbd6285a5502174acc6d55b74f6399c906327e5bbd041ca6974762454fcc90d", 0),
    ("ed94fd3b130800c7d38a08bd8c1a421d13c65a2fcb4b8bbbd6635bc518126a48d9bc2d6f572de4f58c69c650323af3ae4cc8bb222666de0e47de6af2d2bc4f938ecc76cfdd3f70cffd7acf7dfe83eff3f93e9f88e3d3e035ef728112aa7ec3e16abef0bf0f0826044bfd8f72e529a290e08743eeaa2d466772e5cfb1794ff0168aade731c10ccc364049fbc05a6a6911426f078c541dc71735f0db34657ebd4be1d59334a72919e339f45d53e695d9b6542733e19a81c61ff6767625b257188dad3dd4d043d7d1ab3044807f8eeb504ea22488092bec905c828278295624f060a6db3b5b235244906f9a1a449ebe623476603463b6afee6953cc0378e08f7e45622d055d17aaab9a09c4bbfcd583bdfea53411d1b7d7cc528e852fc73cfb2cc689d06dd0d51f06e80d82c5f54175c4f359a42b06de99632250a54d958dd74154ff1e19c395a7cce1b350a9a25d194827acab14bcdbe3fbd7bad19548c20865e35afc66707b5e6c25c4338030401f43b9357f3c19aa55530063a4fca669808d394345dae9602def5c114d1eb9c959327adb88205688158a51cc64faf72aedb527bae230f606fe66ffb01cd6bec3e2c8f799495392e3e8db4f82c1fced022e84269eccd8ce4b96aaa6135b78fbaa1de23e9c72399a5130d39a9e690780c375fac56f5dc17c075eb6611bb02fd23911e14e182809114290b4485f0468664fa55c42959aa7055e0b876ec8be36b115ac72b58a1596e067b7acc1b4802e3d74befddc4cd8586a19bea4eff7b3ba29e29609e69595118e97377c5870633e74ecfdc810c826b927cbcc3bbe79413250b0e0c5290cf76969b37454dd22e4d7aa43b994d2170e089e9a3140295842f2c822bc8e5980398ca5cf356c3bef73abcfedb235c4e7d79791a1b2e6cabc3f366769dd370034bd68cb4fcb83ea447aef17b2d769394062c689f914ea65e646eb3f092983d060fae25b0072f7688099d0cd97ea6914d7ff15a71fbfc9d2ed768e42fbd963bf00e1318fd9e24b16fba73213485dc5fe8ff340e8a445a93612f35217ba70686664c8f42ea6f9febd1ded1cdd87ccc79aa8c5dbb23c413095995374b78fca864df92c06329cb658758013f6048b300fa27f6491eedcceebb0e2ce671f4c959fa54bf069433e05655db98387b87bf370d01aeca7d36eb571fc726bb546978fc0454e7c4bac30ef5638342c2509b8d9516eb6fec6fde508a5307435a8becdae27f6365e3c65953ccd8e377b3260bfdccf4525a2eb66a56c9c24735c3de45ecd7260be818c0ce19135bfd577b2a64574e582e141509c46870ff36018a48214b5677f2bea00925f6656e18023faa36fae23dd8e77e9159a94fcae2a90724228a77c74e0d98c9fd430e4cc2d63e09dd8fcbd64f362df47daa8929a93ce6a76c1f74d029bb604d817c58ee3759bf3f4a4ceca1b2517a34719e7d7bd152b039339bccb6ebbdf411583663591a13c56d37c6da9b14765c905c31d0a0d9611ca369fd3a2223b87ad13db537c7aae4b8ec6978cf96ae95d24d27796a22a40bdb536e85c760d80d0d6ecf5d2f6b9f317a765f2996fc4545905b458cc1d0ca0bc769c7705c32394e7ce96779c6d03542fc435aee6d255829875dee693ddef6144d5d46b9f1f1d8b5aca111e4ecc4ad52a3c66f014ee61e592c4374d13f43579ba34c9f4c9821c2ae148603643e6ded8398d74065849ca511e41c9b3e2520fceb9ff72ea5bfbf885a6dde77bbe5ebc5f8b1e48688f8adee4e0bda6bb8a692ba2f6573344b82344072893f07ade1abe4e96ec5c5289ee59a502a3a21da7fb1bd2fd08b048e9d3612cab6a90616ccfce5c835f1ee2be519c30d9a2a94c80ffba692f8acc580668afc1f9c3e10afb27ac3df415b2626c70c360f68a17aa3a8dd57ebc20d931eaff98fedb98fe09", 0)]
  streams.all fun (digits, cut) => (hex? digits).any fun stream =>
    let d := Deflate.decode stream
    d.ended == .done && d.used == stream.size && all .deflateRaw (if cut = 0 then [d.output] else [d.output.extract 0 cut, d.output.extract cut d.output.size]) == stream

#guard streams_come_back_as_they_were

/-- spec 062 FR17: a name that is none is an error, and a name counts as it is written. -/
theorem formats_have_their_names :
    ["gzip", "deflate", "deflate-raw", "br", "Gzip", ""].map StreamFormat.named = [some .gzip, some .deflate, some .deflateRaw, none, none, none] := rfl

end Compression.Encoders.ChromiumTest
