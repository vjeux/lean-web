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

/-- spec 062 FR17: streams of the pinned zlib-rs for texts that nobody wrote, each with where the first of two chunks ends, or 0 for a text in one chunk: each decodes, and what it decodes to is compressed to the same bytes. They are the shortest of some thousands that together
tell the most single changes of the encoder from it (`cargo xtask mutate`). -/
def streams_come_back_as_they_were : Bool :=
  let streams := [
    ("3336060100", 0), ("abac1c05a0100000", 0), ("5351511d852a600800", 0), ("f3f51d81207ea01d400a0000", 0), ("4b4f4702862696961650d222dd221d00", 0), ("9b3869eae44953274e9d3675f2e4495301", 0),
    ("333237b6300121a155c4c2c9322a7016980600", 0), ("3b73e6cc9933c6672825cf0c497d9ff09a0600", 0), ("1dc8c10d00000c82c0fdb73c36696c7c005205e537b6dcfbc601", 0),
    ("9586310d00200080d200093c0d63ff124e6701196380a026716b1cc65ccf28a1dfd9", 0), ("15c2870d00200c03b0971a4ad6ff8f212cb3a534e86cb2e824ea8f1c50bd002f9db555c1c9a00f", 0),
    ("5bbc68f1a2458b162d06431063f1a2c5100012010b81042034441e44839910d53075606a54ef62fa861500", 0),
    ("fb7a79fffbffbb0f173275dc2eef880f2bfd7661b8c23438f3c3856f17a0eccee1a7f01819613313c65a416120d303d2303401", 352),
    ("cbcccccccc5c978900a36c4201d10c136103f37932473aa057e8bc47b36b14100f8849da2c241a84a69e9d04e78c02da80806117b000", 1108),
    ("7bfcf8f1e3c725c401ae7b8d5038f4011bc3bdc108aa5361080a4062e8b8058984b352ae6c25d936fb7494a8b4a7a64f8803efaf24c2d1bd7b89f7acd7c24828731a8203c630044a8f1023a6ec6ec2623000", 0),
    ("05c18701c0200800b05b11716f29a8d73779a1e933bec2fdd20c4142c4c57c2a54d995a96a37510699b99d25b9d988face143c58caafeeec9a8df92c98a876a6368c4e0b4ffa1d6063294747d29122123f642c24cb7d19f007", 0),
    ("5d50db11c03008fa922dbbff1a3d04d4d6cb53014980aa82a280aa1e5c18dc3cb9a6208a304c3108f81084bbdad863cf16d135ea23e8e31255fefb48cb706c7f3c9d26313020012c620fe26ce33873322f9bda7943b2f75fa4dff7072f", 287),
    ("55910116c0200842ef7f4fbd474fe5a36d6fcd8a102832eac97933bbac3aea57432f0f6a2a4d6695839c339156eaa723bd32b486c12ff040a6bd2a21dd1a29a8ee0d54320a656eb1c43a59bdf4e1c33e6a998af2234333c813838cbadb768747e1a9a261c803c1ed2dfc6c67ca0c29dccb72224f79e0f4b3a824acd31e8e011d0569dc5ecdd980717d12a6433ee93bb407", 493),
    ("735ed4312d61eeddff4bffea7b1c4ddf306fdd34bb97f58fb4964ede995eb7f7a93b074466a40b854204cb67310514fea9bb785ff75755f19b5dcbaea8b832ac715b7eb3dea65e4ef48b4dfd8d8aee83d93f98d609b0465e5b16d4cb68ecb477aabbc8e4d78b7fdef7e6b8cd1ae8127d63054ff0965bb7e4bac3df1994af682ad49a3975e2d7d4bac632c13f470ead39e324786f4255e39f45377cae369e5299995d16afd1bce7d32286033fe6ecb8b3a8a57c53c26a76df773d5b7eed71582f69b05d31e6a92f5f73c142c14f3cb1b38eb144392795371cdccab8333a4ff1d5ae144f2b4e1609c74516be0b788a35ce471f5972e682c7cbd5f1a7ae15450b58ca692f7bc5751e00", 0),
    ("ed93c951c5400c4403e9e54e58e4482ae443bd9ef9dc800070b9caf6d85a9ea456ad2a49158b770e89a2366dc3b74669e254e5e418279b8725d98e2cce8a6b02162f47c7df389e98726da5334f4c46fe991484e6aeb476ad31b8bda675cba3a4aa2f42e7b6f00ecc608c8affab221da81cde489051c08139a040ccb0848167460482d6bfb7e5432498aba00064d181b700dc05b94b709fc2b9514b96884ef18bf6bc9a45cf4ddbc98d014323e0fa4aebe9071177b2df70fbdff1ceec5ee26646b89fe6eb5b6a0c9e1c53fd068f1cb60e119f3737ecb51911fc4a71eac276e2bc434625507d2a7dd7722cfb7431811cb969e29b9286b2c580f6eec196420869c47fcb962260c59afddd6e0c877aef8614baa79067228fb4f2c38e7c01", 1264),
    ("1dd04f48145100c771222890ba48876e85173b44f82f49682f454b9110417f0e9d76c7d999cd5dffa49976ca3731a2995b5aee50b4031a7be90fd9ae3a4fd7357a7bebe0bb08c1fbff7887a0cb04dd8bf5fa832f7cf81132f973fa7ddfddeb59b53258ccc8fda7575296db9ebcdddfdf921e75f294a8d1c7f6d8e048da403f971db213941e959471c2b8e29c11c698648a082988124211a184649c33a158cdbab7c78f178f9d38f38b7dcf3a37fff9d9fcb5bd52f7e07eebc5b63bc996a1dacccaa1cef6d7ad974e26bfdd38fcfbc2910967eabe6b4da5320f9d117bc84affb126538fc62cc719c6cb8d79bc8a225cd5decb380cca78ddc0250d768627ec0767fb7a7b3ace0b2118979c4849b9a29c2bc6a954922bc96853489462f254b6eff2f0807d1a7dd660dd4491f6e6501487c11cda4215bcaa0144bbb866a0dff051557bf31a6cc561b068a23aded0a06ee08206d5380c7c1355346896e5868fea711894f07663167fc56b26aa9b68270e838289b61bcff01b030b062e1a0810d4e08bf66635d8640726d27c4a72c209e54a72a2281592092209a5844892c8d999f1731b3d5d9d1d1d4da481f3ae9d1a4874777675f55eb5732389a95bae9d6f73ddc9f1fcc48fbf8a122195f63c0d3ec66110340af81daea235bc8c76b55730d186f696e23078abc10e0e71e96078a1bd695c36d127edcd6850419b71182c18f81c7d88c3e0491c064513ed1af8ea3f", 0),
    ("edc7d909c0200005b0599f8215941ea0fb97ced1e42f4972f77db52419a39655e72c757d05000000000000000000000000000000000000000000000000000000000000203ff01cabf42477df57dbf39cad658c5ad60b", 11057),
    ("edd1b10d003008c0b05bd9a81003fd7fe8190cb52f88940800000000000000000000000000000000000000000000000000000000e06b67baf26e5700000000000000000000000000000000000000000000000000000000000000b0e94c575e0f0000e01f0f", 0),
    ("edddc90d80301003c05a973b9c21f42ff14294008a662ab05c801d0100000000000000000000000000000000000000000000000000000000000000000000000000003c9ab6eb87714af3a213a8d5baed473ecbf5750e0000000000000000000000000000000000000000000000fee67daeb06d4f54e206", 0)]
  streams.all fun (digits, cut) => (hex? digits).any fun stream =>
    let d := Deflate.decode stream
    d.ended == .done && d.used == stream.size && all .deflateRaw (if cut = 0 then [d.output] else [d.output.extract 0 cut, d.output.extract cut d.output.size]) == stream

#guard streams_come_back_as_they_were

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
