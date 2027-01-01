import Compression.Coding
import Compression.Crc32

/-!
# Tests of the content codings

Bodies that say "Hello", and what is wrong with them, by the rules of each browser. What a browser makes of each is what it was seen to do
(`tests/profiles/rfc9110/`, `rfc9659/`, `rfc9842/`), and the comparisons with the browsers have many more (spec 062 FR16).
-/

namespace Compression.Coding.CodingTest

def hello : ByteArray := "Hello".toUTF8

def raw : ByteArray := ⟨#[0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00]⟩
def zlib (check : UInt8 := 0xF5) : ByteArray := ⟨#[0x78, 0x9C]⟩ ++ raw ++ ⟨#[0x05, 0x8C, 0x01, check]⟩
/-- A gzip member, with FLG and a header's rest that is right for it, and the first byte of its CRC-32. -/
def member (flags : UInt8 := 0) (rest : ByteArray := .empty) (check : UInt8 := 0x82) : ByteArray :=
  ⟨#[0x1F, 0x8B, 0x08, flags, 0, 0, 0, 0, 0, 0xFF]⟩ ++ rest ++ raw ++ ⟨#[check, 0x89, 0xD1, 0xF7, 5, 0, 0, 0]⟩
def brotli : ByteArray := ⟨#[0x0B, 0x02, 0x80, 0x48, 0x65, 0x6C, 0x6C, 0x6F, 0x03]⟩
/-- A frame with one block without compression, whose window has 2^`log` bytes. -/
def frame (log : Nat := 10) : ByteArray :=
  ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x00, ((log - 10) * 8).toUInt8, 0x29, 0x00, 0x00]⟩ ++ hello
/-- The same, with the size of its content, which is one block that repeats a byte. -/
def sized (log size : Nat) : ByteArray :=
  let bytes (n count : Nat) := (List.range count).map fun i => (n / 2 ^ (8 * i)).toUInt8
  ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x80, ((log - 10) * 8).toUInt8] ++ bytes size 4 ++ bytes (size * 8 + 3) 3 ++ [0x61]).toArray⟩

/-- What a recipient gets, or nothing when it fails. -/
def get (rules : Rules) (names : List String) (body : ByteArray) (dictionary : Option DictionaryCoding.Raw := none) (mediaType : Option String := none) : Option ByteArray :=
  let d := decode names body {} rules dictionary mediaType
  if d.ended = .done then some d.output else none

/-- spec 062 FR16: what the texts and each browser make of each body: the rules by name, each with the case of `tests/profiles/` that shows it. -/
def bodies_that_are_not_their_coding : Bool :=
  let row (names : List String) (body : ByteArray) (standard chromium firefox webkit : Option ByteArray) : Bool :=
    get .standard names body == standard && get .chromium names body == chromium && get .firefox names body == firefox &&
      get .webkit names body == webkit
  let all (names : List String) (body : ByteArray) := row names body hello hello hello hello
  let lax (names : List String) (body : ByteArray) := row names body none hello hello hello
  let part := some "He".toUTF8
  -- As they should be, and by the names that a coding has. WebKit knows the names only in small letters, and no Zstandard.
  all ["gzip"] member && all ["x-gzip"] member && row ["GZIP"] member hello hello hello member && all ["deflate"] zlib &&
  all ["br"] brotli && row ["zstd"] frame hello hello hello frame && all [] hello &&
  all ["gzip", "deflate"] (⟨#[0x78, 0x01, 0x01, 25, 0, 230, 255]⟩ ++ member ++ ⟨#[0x61, 0x57, 0x08, 0x2B]⟩) &&
  -- No coding of these names: the body as it came, also when another one is known, which Firefox undoes (`coding-that-nobody-knows`).
  row ["compress"] zlib zlib zlib zlib zlib && row ["gzip", "identity"] member member member hello member &&
  -- Ten codings are undone, more fail in Chromium, and Firefox looks at the first 16 (`ten-codings`, `gzip-as-the-sixteenth-coding`,
  -- `gzip-as-the-seventeenth-coding`). An empty body ends early in each of them.
  row (List.replicate 10 "gzip") .empty none (some .empty) (some .empty) (some .empty) &&
  (get .chromium (List.replicate 11 "gzip") .empty).isNone &&
  row (List.replicate 16 "x" ++ ["gzip"]) member member member member member &&
  row (List.replicate 15 "x" ++ ["gzip"]) member member member hello member &&
  -- Check values (`gzip-with-another-crc32`, `-crc16`, `-a-reserved-bit`, `deflate-with-another-adler32`): WebKit gives back what it can't undo.
  row ["gzip"] (member (check := 0x83)) none hello hello (member (check := 0x83)) &&
  row ["gzip"] (member (flags := 2) (rest := ⟨#[0, 0]⟩)) none hello hello (member (flags := 2) (rest := ⟨#[0, 0]⟩)) &&
  row ["gzip"] (member (flags := 0x20)) none hello none (member (flags := 0x20)) &&
  row ["deflate"] (zlib 0xF4) none none none (zlib 0xF4) &&
  -- What follows the stream (`gzip-with-bytes-behind-it`, `gzip-with-two-members`, `deflate-with-bytes-behind-it`, `br-with-bytes-behind-it`,
  -- `zstd-with-bytes-behind-it`).
  lax ["gzip"] (member ++ hello) && row ["gzip"] (member ++ member) (some (hello ++ hello)) hello hello hello &&
  lax ["deflate"] (zlib ++ hello) && lax ["br"] (brotli ++ hello) &&
  row ["zstd"] (frame ++ hello) none none none (frame ++ hello) &&
  row ["zstd"] (frame ++ frame) (some (hello ++ hello)) (hello ++ hello) (hello ++ hello) (frame ++ frame) &&
  -- A body that is not what its coding says, but begins like it, fails in WebKit too, though nothing of it was given out.
  -- Bodies that end early: in the trailer, in the data, and before anything (`gzip-that-ends-in-its-trailer`, `-in-its-data`, `gzip-of-nothing`).
  lax ["gzip"] (member.extract 0 20) && lax ["deflate"] (zlib.extract 0 10) &&
  row ["gzip"] (member.extract 0 13) none part part part && row ["deflate"] (zlib.extract 0 5) none part part part &&
  row ["gzip"] .empty none (some .empty) (some .empty) (some .empty) &&
  row ["zstd"] .empty none (some .empty) (some .empty) (some .empty) &&
  -- What is something else (`deflate-without-its-wrapper`, `-and-more`, `gzip-that-is-a-text`).
  lax ["deflate"] raw && row ["deflate"] (raw ++ hello) none none none hello && row ["gzip"] hello none none none hello &&
  row ["deflate"] hello none none none hello && row ["br"] "Hello, Brotli".toUTF8 none none none none &&
  row ["zstd"] hello none none none hello &&
  -- Windows of 8 MB and more, which only a frame may have that is decoded at once: it fits into 64 KB, or into 128 KB.
  (get .standard ["zstd"] (frame 23)).isSome && (get .firefox ["zstd"] (frame 23)).isSome &&
  row ["zstd"] (frame 24) none none none (frame 24) &&
  (get .chromium ["zstd"] (sized 24 65536)).isSome && (get .chromium ["zstd"] (sized 24 65537)).isNone &&
  (get .firefox ["zstd"] (sized 24 131072)).isSome && (get .firefox ["zstd"] (sized 24 131073)).isNone &&
  (get .standard ["zstd"] (sized 24 1)).isNone && get .webkit ["zstd"] (sized 24 1) == some (sized 24 1) &&
  -- A block of no bytes that should be compressed (`empty-compressed-block`): Chromium has Zstandard's rules from before 1.6, Firefox those of 1.6.
  let empty : ByteArray := ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00, 0x04, 0x00, 0x00]⟩ ++ frame.extract 6 14
  row ["zstd"] empty none hello none empty &&
  -- A frame with a window of 1 KB that says its size, 1,025 bytes, and has them in one Raw_Block (`raw-block-above-the-window`): Chromium decodes it at once by
  -- the rules before 1.6. Without its size it comes in pieces, and fails there too.
  let raw (sized : Bool) : ByteArray := ⟨#[0x28, 0xB5, 0x2F, 0xFD, if sized then 0x40 else 0x00, 0x00] ++ (if sized then #[0x01, 0x03] else #[]) ++
    #[0x09, 0x20, 0x00] ++ Array.replicate 1025 0x61⟩
  let bytes : ByteArray := ⟨Array.replicate 1025 0x61⟩
  row ["zstd"] (raw true) none bytes none (raw true) && row ["zstd"] (raw false) none none none (raw false)

#guard bodies_that_are_not_their_coding

/-- spec 062 FR16: a body in `dcb` or `dcz` that ends within its header (`dcb-that-ends-in-its-header`, `dcz-that-ends-in-its-header`). -/
def headers_that_end_early : Bool :=
  let known : DictionaryCoding.Raw := { content := "abcdefgh".toUTF8, hash := ⟨Array.replicate 32 0xAB⟩ }
  let row (name : String) (body : ByteArray) :=
    (decode [name] body {} .standard known).ended == .needsInput && get .chromium [name] body known == none &&
      get .firefox [name] body known == some .empty && get .webkit [name] body known == some body
  row "dcb" ⟨#[0xFF, 0x44, 0x43, 0x42]⟩ && row "dcz" ⟨#[0x5E, 0x2A, 0x4D, 0x18, 0x20, 0, 0]⟩ &&
  row "dcb" (⟨#[0xFF, 0x44, 0x43, 0x42]⟩ ++ ⟨Array.replicate 31 0xAB⟩)

#guard headers_that_end_early


/-- spec 062 FR16: WebKit gives a body as it came whose only coding is `gzip` and whose media type is that of a gzip file (`gzip-that-is-a-gzip-file`). Parameters, spaces and cases don't count there; another type, a second coding or
another one does. The others undo it. -/
def gzip_files_that_say_what_they_are : Bool :=
  let of (rules : Rules) (names : List String) (body : ByteArray) (mediaType : String) := get rules names body none (some mediaType)
  let same := ["application/gzip", "application/x-gzip", "Application/GZIP", " application/gzip ;q=\"a\"", "application/x-gzip;"]
  let others := ["application/gzip2", "application/x-gunzip", "text/plain; application/gzip", "application/gzip, text/plain", ""]
  ["gzip", "x-gzip"].all (fun name =>
    same.all (fun type => of .webkit [name] member type == some member && [Rules.standard, .chromium, .firefox].all fun rules => of rules [name] member type == some hello) &&
    others.all fun type => of .webkit [name] member type == some hello) &&
  of .webkit ["deflate"] zlib "application/gzip" == some hello && of .webkit ["br"] brotli "application/x-gzip" == some hello && of .webkit ["gzip", "gzip"] member "application/gzip" == some hello

#guard gzip_files_that_say_what_they_are

/-- spec 062 FR16: `dcb` and `dcz` in the browsers (`tests/profiles/rfc9842/`): Firefox looks neither at the hash nor at the header of `dcz`, and WebKit
knows no dictionaries. -/
def dictionaries_of_the_browsers : Bool :=
  let known : DictionaryCoding.Raw := { content := "abcdefgh".toUTF8, hash := ⟨Array.replicate 32 0xAB⟩ }
  let other : ByteArray := ⟨Array.replicate 32 0⟩
  let dcb (hash : ByteArray) := ⟨#[0xFF, 0x44, 0x43, 0x42]⟩ ++ hash ++ brotli
  let dczHeader (hash : ByteArray) : ByteArray := ⟨#[0x5E, 0x2A, 0x4D, 0x18, 0x20, 0, 0, 0]⟩ ++ hash
  let small := "hello".toUTF8
  let ownFrame := frame.extract 0 9 ++ small
  let row (name : String) (body : ByteArray) (standard chromium firefox webkit : Option ByteArray) :=
    get .standard [name] body known == standard && get .chromium [name] body known == chromium &&
      get .firefox [name] body known == firefox && get .webkit [name] body known == webkit
  row "dcb" (dcb known.hash) hello hello hello (dcb known.hash) &&
  row "dcb" (dcb other) none none hello (dcb other) &&
  row "dcz" (dczHeader known.hash ++ ownFrame) small small small (dczHeader known.hash ++ ownFrame) &&
  row "dcz" (dczHeader other ++ ownFrame) none none small (dczHeader other ++ ownFrame) &&
  row "dcz" ownFrame none none small ownFrame &&
  -- Without a dictionary there is none to decode with.
  (get .standard ["dcb"] (dcb known.hash)).isNone

#guard dictionaries_of_the_browsers


/-- The frame of `rfc9659/block-that-decodes-to-more`, whose second block decodes to more than Block_Maximum_Size. -/
def tooLarge : ByteArray := hex (
  "28b52ffdc20800009d0d000000000000bc030022c01450b1880048000c10f80130a080020a28a080020a28a0006ea080020a28a080020ac3bbe0" ++
  "060a28a080020a28a080020a28a080020a28a080020a28601d0fa080020a28601d0fa080020a28a080020ac30211010228101040492081442281" ++
  "880408a7a052180e0420c0fffffff73f40860d005f08552900745084cc3a21d9920f463ad325ccf5746b7959e24e2e8cb085ed44d4d6e8a294a4" ++
  "9630ba0a3aa48cd30eb13496007d1ca39ae696efcbd9f08fd2941a4c449ae99a46519871461d21233c4154d6cf5833091923cdd6c34da7f1460a" ++
  "1a0248053f4d7d258300dcdf09e24d92e26b8cc7331e9e5e38ac92deedd2724a6744a4e8ed09dc1c096c33dc3aa0745662d0468c25021c50d06b" ++
  "0ab1304dcbe656b7e27692194c6bbaa8740a01ed08aed9f3614d38f56903d6f5d91972a8813c0924d58714981a76ed33b757287d42de520e21b6" ++
  "f5283ac44d8ad2e7d66fe8e71a7123dc6998b3b798f5cc1c80019cc10bcd14c431fea767d9cc4a40a9c392711896336958776bd0b4e92206cc22" ++
  "f5d38cb7f39cac576240770a6cf5468fcbacdc1eccf0ac9c34b2b71ff5770ad5e90483d5a109521a49f8207f592462309bdc6e0fed1dea4dae69" ++
  "675bcd6b38413a25d24ad6948e09284d87f421f1ea6b6b33a76ca3340e768ed509b53ff528a8cf7d6106cb0941ed192283abcbba94d01e6c43de" ++
  "e2f59d466fd98f98e27fa16b0aa17f783e9f3c1aa4f6b277960f67c3df76cd8f2896e757b7f4767f0fe8819c2330ed44e454301661d61fc24408" ++
  "588ff8c65978fc673186a469dfdedfb1349d714980c40aac80578639868ce73f9238da02289823253ed4d6509c7c50f0a70bc279cf0b6b420bac" ++
  "0142cf54969cd0c7716b713325490dd446e68c79498a014b4a20b87c8e71d2b476225a9a03560923236648423a0f486230f376783a04714dd66b" ++
  "cb8196c2b30bd9d21db2e40a5a9aacf644871d9fc183d4f51d14f3c648743ee6cc6748ef7ded22830216c7e696462478dce69a300528564ff5a9" ++
  "982cb0f33a0944280624423ab34e5e4609e96941cfa7b296d51ef10b3c4d43d65952f02542f5d994220d9e20e79e3f384a9b43223006dcd69633" ++
  "d952f3ea542298d45f5f0689c2004c4a4c33981d3f92304d04b44cdea0cfd9ac0952dc9acfc29c4332a80b999630dc7cf38f25048c86301a1d9c" ++
  "59e403d06b3856da58200496679d7c0ea8c74d72ef5222cc7698e742797f48307f80710556960d7d3ae2460bcfac4b72b88e98ba0ad0482505a2" ++
  "23a0b1f5401cf39ab75643e633341ef1392c22abe70129f69d46b7580b66d9f571dc41543c7157e24802dc813030809d57e228e7fecf81f80f22" ++
  "749a09f504b877f4b1447479490b4114570b4c416b86e60bf225d94266f53ce779a9d4774a2422f3d20e29abf64489dc9843c60df596252eea19" ++
  "467498a7062543770922ed830e314fccd24aae9929140a4b4a3c29259cf06642ae445fb26a23b54d54ae460ec6c1345f4814f58c3a099e25798c" ++
  "f11c8e22d94ed5e648769d779f44468e1c013977f14e02d0714948ab980f4e300b85c609614283e296745766e4a1d629489609d67642b7c35900" ++
  "7f25f2694fdc98ed5e66221f780ded336b36569a23947f020df5690a4ce2f38f77b0d98a0646f0081e21e2cb6fb50df8b7d61f34d00467b69439" ++
  "2c3ad0c496860bf18c31566eea063044007786f58cb1e2c40936a44405e2ed4ee2acdca39cf372228c28c7c2c462df8ed2449925cb4e9d4894f8" ++
  "b71d28ea5a8f3a48b2d92ce23e23f4d6f52122f24de257b14c54308c5e5a9d8c508e89d661f1368f214a4e4ff51fd604779ded69c258b3d3740b" ++
  "528ee62cd5a04359d0cd8c14983c699608a1e2aed3e732230aa4a4b86c4f1880cd9acb6befd281d9f4b1a179d24fe4718cb6747442d52343469b" ++
  "3f392446e4b00d710b69bab305b746b143b009871ff098a446818c0bf40f09306e9cd60a8638068002300041e9f84767a805cd3309cc0f49d72f" ++
  "2071c99c3fbf2e9f4e0158e607")

/-- spec 062 FR16: what its sequences add is held to Block_Maximum_Size by the text and Firefox, and to 128 KB by Chromium, which decodes it at once; and with a
larger window every one of them takes it. Chromium gave 3,485 bytes with this CRC-32. -/
def blocks_that_decode_to_more : Bool :=
  let wide := tooLarge.set! 5 0x10
  (get .standard ["zstd"] tooLarge).isNone && (get .firefox ["zstd"] tooLarge).isNone &&
  ((get .chromium ["zstd"] tooLarge).map fun out => (out.size, Crc32.of out)) == some (3485, 0x0D089CB0) &&
  get .standard ["zstd"] wide == get .chromium ["zstd"] tooLarge && get .firefox ["zstd"] wide == get .chromium ["zstd"] tooLarge

#guard blocks_that_decode_to_more


/-- spec 062 FR16: Firefox's converters give their output in buffers, and Firefox reads a stream of `deflate` that fails as zlib again without its wrapper from
the beginning of the piece in which it failed (`deflate-read-again-from-a-piece`); without buffers the inner stream fails. And a body of 12 bytes, raw DEFLATE
whose first two bytes look like a zlib header: the zlib attempt gives out two full buffers of 36 bytes before its ADLER32 fails, and the bytes in its third are
lost; then the raw stream gives its 7 bytes. Chromium and WebKit read it raw from the beginning. A third body is read again twice
(`deflate-read-again-twice`), and a fourth comes out of `gzip`, whose header is not in its first piece (`deflate-read-again-under-gzip`). A stream that asks
for a dictionary is not read again (`deflate-that-asks-for-a-dictionary`). WebKit gives nothing back of a stream that has given more than 8,192 bytes when it
fails (`deflate-that-fails-after-8-KB`). -/
def deflate_read_again_from_a_piece : Bool :=
  let body := hex "7801ab60643cc269fdedd3281805a360148c8251300a46c128187280010800dfe63e48"
  let firefox := decode ["deflate", "deflate"] body {} .firefox
  let small := hex "480d7bf284f60000930b59a1"
  let raw := hex "f60000930b59a1"
  let twice := decode ["deflate", "deflate"] (hex "bdc1311100300cc430976b58657d1065e720e8d68b44d1e69b174029da2c00f4146d160c") {} .firefox
  let under := decode ["deflate", "gzip"] (hex ("1f8b080000000000040305c1010d00000c02a0d9c7c6c47a9f4f48730f000000" ++
    "0000000000000000000000000000000000000000000000000000000000000000000030")) {} .firefox
  let asks := hex "782000dfff6262626262626262626262626262626262626262626262626262626262626262010300fcff636363"
  let long := (hex "780101204edfb1") ++ ⟨Array.replicate 20000 0xF2⟩ ++ hex "00000007"
  firefox.ended == .done && firefox.output.size == 2500 && Crc32.of firefox.output == 0x5C57F318 &&
  (decode ["deflate", "deflate"] body {} { Rules.firefox with hasBuffers := false }).ended matches .error _ &&
  (get .firefox ["deflate"] small) == some (⟨Array.replicate 72 0xE4⟩ ++ raw) &&
  (get .chromium ["deflate"] small) == some raw && (get .webkit ["deflate"] small) == some raw &&
  twice.ended == .done && twice.output == ⟨Array.replicate 98 0xA4 ++ #[0, 0] ++ Array.replicate 200 0xA4⟩ &&
  under.ended == .done && under.output.size == 303 && Crc32.of under.output == 0xED58F75C &&
  (get .firefox ["deflate"] asks).isNone && (get .chromium ["deflate"] asks) == some (⟨Array.replicate 32 0x62 ++ #[0x63, 0x63, 0x63]⟩) &&
  (get .webkit ["deflate"] long).isNone && (get .webkit ["deflate"] ((hex "7801010500faff") ++ ⟨Array.replicate 5 0xF2⟩ ++ hex "00000007")).isSome &&
  buffersOf [35] == [105] && buffersOf [10, 20, 30] == [30, 60, 60] && buffersOf [10, 12] == [30, 30]
#guard deflate_read_again_from_a_piece


/-- spec 062 FR16: Chromium keeps the dictionary of `dcz` in reach after the window, also in a frame that comes in pieces
(`dcz-dictionary-after-the-window-in-pieces`); Firefox refuses the copy, and the text asks for more of a frame without its last block. -/
def dictionaries_after_the_window : Bool :=
  let body := hex "5e2a4d182000000019efc359ef3c5109da8ad29dbb057d3a7cf11f08294423bf987841befc7eb5fc28b52ffd02040000ec13001a1e3c09784016c0300400669c71860b0d0083ab0ce68378e38ceb7e0ff41d60df01b80300c01b1c99d0ed176e38c8f06101fb0e695cf7453bbc039e40373fc0be27e2ef603840ef1cdcd83fc70f1c32ee12e87b0dd89d03b80fb0ef2d001b679c031cc003f65d80efc0dfb9980b02b9f86bc0b99f03ce7e80dd3d800b750075007300140804680f0a3207f120715c200c60559c8b8147a14121840b0400189a050c0d182c2a0e231311d1007b30f02ad700aa89ba1a3c642e0c74e2408346e940884019d0000760a4040f201e03380d229d041a5c603080070407030ac0630940810c0601c81000e4e000d18041011753a63d002000c1440d340364042420d08052c001d5bb203860a13daca999021a0406cdc023c3d1503d054428402372d190804565a002ea3c116bba1800c4a380070f1b100028686c38d8022a9782011109840114904100f440442e0d204068160a707048b0a001f4e05dad38a60124241438c00ca099348e425465340809342613cd8a80e05420c85060a9a8c8640fbd8020a16140f30810e93c2817506b884018014f010b007040a2454820302860c126a1417691b930321600d87818649181060c9487012a9e024fd312c801081901a206218244d310c001140b04345060e080013043120b9c03032c5ccf9ba4ea099108159aa9000028401ca0793428208106024f010340600041f024a04940690f72bca700a8c1c200ae41e5a2620005600f056412029e8a42cfb33170b1b15c94040a9000408289c6030ac8d04468063019968906e641020e0f46b914783cd2810220af008cc680011e884680818c5e1ca86404050831040042400041105e10022110000110002000027954929200880bcc4b002600d019a84248a80a084401008d1900708006b00420400002fc1f00c9c1fc01552ac07515d0ff2a40ff01b33322a4fc8e0804f2ff"
  let content := hex "796f752061206f6620697420616e64206974206f662074686520746865205f"
  let known : DictionaryCoding.Raw := { content, hash := body.extract 8 40 }
  let chromium := decode ["dcz"] body {} .chromium known
  chromium.ended == .done && chromium.output.size == 3072 && Crc32.of chromium.output == 0x3A6C27AD &&
  (get .firefox ["dcz"] body known).isNone && (decode ["dcz"] body {} .standard known).ended == .needsInput

#guard dictionaries_after_the_window

/-- spec 062 FR16: a frame without content whose RLE_Block repeats its byte no time (`rfc8878/rle-block-in-a-frame-without-content`), behind another
frame: Chromium and Firefox decode such a frame at once, and take it; the text does not. -/
def empty_repeats : Bool :=
  let body := hex "28b52ffd00000000000000000300005028b52ffd20000300005028"
  (get .chromium ["zstd"] body) == some .empty && (get .firefox ["zstd"] body) == some .empty && (get .standard ["zstd"] body).isNone

#guard empty_repeats

/-- spec 062 FR16: 20,000 times "a" in `br` without an end, with windows of 2¹⁰, 2¹³, 2¹⁴ and 2²² bytes. libsoup calls the decoder with room for 8,192 bytes, and not again when it
asks for more input and there is none, which it does as soon as its window isn't full of what is left (`br-that-is-cut-behind-8-KB`). -/
def bodies_in_br_that_are_cut_short : Bool :=
  let bodies := [hex "217c38c12f11168f0502d94500", hex "517c38c12f11168f0502d94500", hex "617c38c12f11168f0502d94500", hex "8b0f27f825c2e2b14020bb08c000"]
  let size (rules : Rules) (body : ByteArray) := (get rules ["br"] body).map (·.size)
  bodies.all (fun body => size .chromium body == some 20000 && size .firefox body == some 20000 && (size .standard body).isNone) &&
  bodies.map (size .webkit) == [some 20000, some 16384, some 16384, some 8192] &&
  -- Undone twice, a small one is one piece of input for the second decoder too.
  size .webkit (bodies.getD 3 .empty) == (get .webkit ["br", "br"] (Gen.Brotli.BrotliCompressTrivial (bodies.getD 3 .empty))).map (·.size) &&
  -- Two pieces of input: a call with the second one gives what there is room for, too.
  brotliCalls 8192 (2 ^ 22) (fun _ => 0) [(8040, 47000), (8041, 47003)] == [8192, 16384] &&
  brotliCalls 8192 (2 ^ 22) (fun _ => 0) [(8040, 47000)] == [8192] &&
  -- With a window that is full of what is left the first piece is given once more, if it has the bytes for that; otherwise it is used, and the next one comes.
  brotliCalls 8192 (2 ^ 13) (· / 8) [(3000, 20000), (6000, 24000)] == [8192, 16384, 24000] &&
  brotliCalls 8192 (2 ^ 13) (· / 4) [(3000, 20000), (6000, 24000)] == [8192, 16384] &&
  brotliCalls 8192 (2 ^ 13) (fun out => if out < 24576 then out / 4 else 8039) [(8039, 24576), (10048, 28835)] == [8192, 16384, 24576] &&
  Rules.webkit.pieces 8192 20000 == [8192, 16384, 20000] && { Rules.webkit with comesFirst := 8038 }.pieces 8192 16230 == [8038, 16230] &&
  { Rules.webkit with comesFirst := 8038 }.pieces 8192 16231 == [8038, 16230, 16231] && Rules.webkit.pieces 8192 0 == [0]

#guard bodies_in_br_that_are_cut_short

/-- spec 062 FR16: WebKit gives a body back as it came when the first call of its decoder fails: one whose error comes behind no more than 8,192 bytes of output, in the
first piece of the body. With 8,192 and 8,193 times "a", and another CRC-32 behind them, or a block that is none; and with content that is only stored, of which the
first piece has the CRC-32, or not. -/
def bodies_that_are_given_back : Bool :=
  let same (rules : Rules) (body : ByteArray) := get rules ["gzip"] body == some body
  let fails (rules : Rules) (body : ByteArray) := (get rules ["gzip"] body).isNone
  let stored (n : Nat) : ByteArray :=
    ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 3, 1, (n % 256).toUInt8, (n / 256).toUInt8, (255 - n % 256).toUInt8, (255 - n / 256).toUInt8] ++
      Array.replicate n 0x61 ++ Array.replicate 8 0⟩
  let webkit := { Rules.webkit with comesFirst := 8038 }
  same .webkit (hex "1f8b0800000000000003edc1010d000000c2a0acef5fc21c6e400100000000000000ef06d4666f0d00200000") && fails .webkit (hex "1f8b0800000000000003edc1010d000000c2a0acef5fc21c6e400100000000000000f7067ff7031e01200000") && same .webkit (hex "1f8b0800000000000003ecc1010d000000c2a0acef5fc21c6e400100000000000000ef060000ffff070000000000") && fails .webkit (hex "1f8b0800000000000003ecc1010d000000c2a0acef5fc21c6e400100000000000000f7060000ffff070000000000") &&
  same webkit (stored 8019) && fails webkit (stored 8020) && same .webkit (stored 8020) && fails .webkit (stored 8192) &&
  -- Where the calls of zlib end: with a piece that it has used, or without room.
  zlibCalls 8192 (fun out => out / 10) [(500, 5000), (3000, 30000)] == [5000, 13192, 21384, 29576, 30000] && zlibCalls 8192 id [(0, 0)] == [0] &&
  placesOf [5000, 5000, 13192, 13192] == [5000, 13192]

#guard bodies_that_are_given_back

end Compression.Coding.CodingTest
