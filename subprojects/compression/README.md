# Compression formats

The compressed formats that a browser reads: DEFLATE with its zlib and gzip wrappers, Brotli, Zstandard, and the LZW of GIF. PNG, WOFF2, HTTP and Compression Streams decode through them.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Compression`. Each block below is a whole file, and `-- …` has what a command prints.

**Each format** has a function that takes bytes and gives what they decode to:

```lean
import Compression.Gzip
import Compression.Zlib
import Compression.Brotli.Stream
import Compression.Zstd.Frame
import Compression.Lzw.Expand
open Compression

#eval Gzip.decode (hex "1f8b 0800 0000 0000 0003 f348 cdc9 c907 0082 89d1 f705 0000 00")
-- { output := "Hello".toUTF8, used := 25, ended := Compression.End.done }
#eval Zlib.decode (hex "789c f348 cdc9 c907 0005 8c01 f5")
-- { output := "Hello".toUTF8, used := 13, ended := Compression.End.done }
#eval Deflate.decode (hex "f348 cdc9 c907 00")
-- { output := "Hello".toUTF8, used := 7, ended := Compression.End.done }
#eval Brotli.decode (hex "0b02 8048 656c 6c6f 03")
-- { output := "Hello".toUTF8, used := 9, ended := Compression.End.done }
#eval Zstd.decode (hex "28b5 2ffd 2005 2900 0048 656c 6c6f")
-- { output := "Hello".toUTF8, used := 14, ended := Compression.End.done }

-- the pixels of a GIF's image, by its minimum code size and its codes
#eval Lzw.decode 2 (hex "8c2d 9905")
-- { output := [1, 1, 1, 1, 1, 2, 2, 2, 2, 2], used := 4, ended := Compression.End.done }
```

The input is a `ByteArray`, as `IO.FS.readBinFile` reads one; `hex` is there to write a short one down.

**What comes back** has always three parts: the output as far as it goes, how many bytes of the input that took, and how it ended. Nothing throws, and nothing runs forever:

```lean
import Compression.Gzip
open Compression

-- cut short: more input is needed, and what is there so far is given
#eval Gzip.decode (hex "1f8b 0800 0000 0000 0003 f348 cdc9")
-- { output := "Hel".toUTF8, used := 14, ended := Compression.End.needsInput }

-- broken: the check value is another one. Each way to be malformed has a name
#eval Gzip.decode (hex "1f8b 0800 0000 0000 0003 f348 cdc9 c907 0000 0000 0005 0000 00")
-- { output := "Hello".toUTF8, used := 17, ended := Compression.End.error (Compression.Gzip.Error.dataCheck) }

-- too large: these 29 bytes are a thousand zeros, and no more than five are wanted
#eval Gzip.decode (hex "1f8b 0800 0000 0000 0003 6360 1805 a360 140c 7700 0080 170b 06e8 0300 00") { output := some 5 }
-- { output := [0, 0, 0, 0, 0], used := 14, ended := Compression.End.limit (Compression.Limit.output) }

-- in a program
def text (data : ByteArray) : Except String String :=
  match Gzip.decode data { output := some 1000000 } with
  | { output, ended := .done, .. } => .ok ((String.fromUTF8? output).getD "no text")
  | { ended := .needsInput, .. } => .error "it is cut short"
  | { ended := .limit _, .. } => .error "it is too large"
  | { ended := .error e, .. } => .error s!"it is malformed: {repr e}"

#eval text (hex "1f8b 0800 0000 0000 0003 f348 cdc9 c907 0082 89d1 f705 0000 00")
-- Except.ok "Hello"
```

The limits are `output`, `ratio` (bytes of output for each byte of input) and `window` (how large a window a stream may ask for).

**As the standard says, or as browsers do:** where the two are not the same, `rules` says which is meant. Without it, it is the standard:

```lean
import Compression.Deflate.Inflate
open Compression

-- a block whose header has 31 codes for distances: the standard allows it, and zlib, which all browsers have, does not
def block := hex "0dde 8100 0000 0080 20d6 fc25 3e13 0b"
#eval Deflate.decode block
-- { output := "aaaa".toUTF8, used := 15, ended := Compression.End.done }
#eval Deflate.decode block (rules := .zlib)
-- { output := "".toUTF8, used := 0, ended := Compression.End.error (Compression.Deflate.Error.tooManySymbols) }
```

Brotli and Zstandard have `.reference` for the same: what the programs of their authors do. LZW has a rule for each browser: `.wuffs`, which is Chromium's decoder, `.firefox` and `.webkit`.

**A file with several members, a dictionary, and the checksums:**

```lean
import Compression.Gzip
import Compression.Zlib
import Compression.Zstd.Frame
import Compression.XxHash.Digest
open Compression

-- "Hel" and "lo", each compressed by itself: all of the file, and only its first member
def file := hex "1f8b 0800 0000 0000 0003 f348 cd01 00fb b746 dd03 0000 001f 8b08 0000 0000 0000 03cb c907 009d 4a9c 5502 0000 00"
#eval Gzip.decodeFile file
-- { output := "Hello".toUTF8, used := 45, ended := Compression.End.done }
#eval Gzip.decode file
-- { output := "Hel".toUTF8, used := 23, ended := Compression.End.done }
#eval Zstd.decodeFrames (hex "28b5 2ffd 2003 1900 0048 656c 28b5 2ffd 2002 1100 006c 6f")
-- { output := "Hello".toUTF8, used := 23, ended := Compression.End.done }

-- a text that both sides know before the stream
def known := "Hello, world. ".toUTF8
#eval Zlib.decode (hex "78bb 2522 04b7 f3c0 c6f3 494d ccd3 0300 781a 08a5") (dictionaries := [known])
-- { output := "Hello, world. Hello, Lean.".toUTF8, used := 20, ended := Compression.End.done }
def frame := hex "28b5 2ffd 201a 5d00 0028 4c65 616e 2e01 00f1 4d20"
#eval (Zstd.Dictionary.of known).map fun dictionary => Zstd.decode frame (dictionary := dictionary)
-- Except.ok { output := "Hello, world. Hello, Lean.".toUTF8, used := 20, ended := Compression.End.done }

#eval (Crc32.of "Hello".toUTF8, Adler32.of "Hello".toUTF8, XxHash.digest64 "Hello".toUTF8)
-- (4157704578, 93061621, 753694413698530628)

-- a check value goes on with the next piece
#eval Crc32.update (Crc32.of "Hel".toUTF8) "lo".toUTF8
-- 4157704578
```

**In a proof of your own:** for each format there is a theorem that says what holds of every input: `Gzip.gzip_is_faithful` and `Zlib.zlib_is_faithful` are in the modules of their decoders, and `Deflate.inflate_is_faithful`, `Brotli.brotli_is_faithful`, `Zstd.zstd_is_faithful` and `Lzw.lzw_is_faithful` in `Compression.Deflate.Laws`, `Compression.Brotli.Laws`, `Compression.Zstd.Laws` and `Compression.Lzw.Laws`. These follow in one line each:

```lean
import Compression.Gzip
open Compression

-- What follows a complete stream changes nothing, so nobody has to cut it off first.
example {data : ByteArray} (h : (Gzip.decode data).ended = .done) (more : ByteArray) :
    Gzip.decode (data ++ more) = Gzip.decode data :=
  (Gzip.gzip_is_faithful {} .standard).append h more

-- A stream that is cut short always says so.
example {data : ByteArray} {n : Nat} (h : n < (Gzip.decode data).used) :
    (Gzip.decode (data.extract 0 n)).ended = .needsInput :=
  (Gzip.gzip_is_faithful {} .standard).fewer h

-- No input gives more than the limit.
example (data : ByteArray) : (Gzip.decode data { output := some 1000 }).output.size ≤ 1000 :=
  ((Gzip.gzip_is_faithful { output := some 1000 } .standard).allows data).1 1000 rfl
```

**Writing** is a choice, so for each format there is a relation that has everything that a compressor may write for an input: `Deflate.Compresses`, `Zlib.Compresses`, `Gzip.Compresses`, `Brotli.Compresses`, `Zstd.Compresses`, with the theorem that it decodes to that input. A compressor of your own is right when what it writes is in there. These are:

```lean
import Compression.Brotli.Compress
import Compression.Deflate.Search
import Compression.Zstd.Compress
open Compression

def poem := "a rose is a rose is a rose is a rose".toUTF8

-- DEFLATE by the algorithm of RFC 1951 §4
#eval (poem.size, (Deflate.compress poem).size, (Deflate.decode (Deflate.compress poem)).output == poem)
-- (36, 14, true)

-- the others only store so far
#eval (Zstd.store poem).size
-- 48

example (input : ByteArray) : (Zstd.decode (Zstd.store input)).output = input := by
  rw [show Zstd.decode (Zstd.store input) = _ from (Zstd.stored_frames_decode input).1]
```

**The body of a response** is undone by its content codings, from the last to the first, by the rules of a recipient: `.standard` is RFC 9110's and RFC 9659's, and `.chromium`, `.firefox` and `.webkit` what each browser was seen to do with a body that is not what its codings say (spec 062 FR16). A browser that can't undo a body may give it as it came, so the output is what a page sees:

```lean
import Compression.Coding
open Compression

-- "Hello" in gzip, whose CRC-32 is wrong
def body := hex "1f8b 0800 0000 0000 00ff f348 cdc9 c907 0083 89d1 f705 0000 00"

#eval (Coding.decode ["gzip"] body).ended
-- Compression.End.error (Compression.Coding.Error.gzip (Compression.Gzip.Error.dataCheck))

#eval String.fromUTF8? (Coding.decode ["gzip"] body (rules := .chromium)).output
-- some "Hello"

-- WebKit gives back what it can't undo
#eval (Coding.decode ["gzip"] body (rules := .webkit)).output == body
-- true
```

**What `CompressionStream` and `DecompressionStream` give a page** in each browser: for each chunk that the page writes the pieces that come out, and at last those for the end. The bytes are those of the browser, which depend on the chunks, and a stream that fails has the browser's message (spec 062 FR17, FR5):

```lean
import Compression.Encoders.Firefox
import Compression.Encoders.WebKit
import Compression.Decoders.Firefox
open Compression

-- Firefox asks for the level 6 and WebKit for 5, which stands in the header of zlib
#eval (Encoders.Firefox.compress .deflate ["a".toUTF8]).flatten == [hex "789c", hex "4b04 0000 6200 62"]
-- true
#eval (Encoders.WebKit.compress .deflate ["a".toUTF8]).flatten == [hex "785e", hex "4b04 0000 6200 62"]
-- true

-- only Firefox has `brotli`, where all comes at the end
#eval Encoders.Firefox.compressBrotli ["a".toUTF8] == [[], [hex "0b00 8061 03"]]
-- true

#eval (Decoders.Firefox.decompress .deflate ["no zlib".toUTF8]).map (·.failed)
-- [some "The input data is corrupted: incorrect header check"]
```

What such an encoder writes decodes to what the page wrote, whatever its chunks are: `Encoders.Chromium.chromium_streams_decode_to_their_input` and its siblings for Firefox and WebKit, and `Encoders.Firefox.firefox_brotli_streams_decode_to_their_input` for `brotli`.

**What isn't here:** the frames that Zstandard had before its version 0.8, which RFC 8878 leaves out, and an encoder that is no browser's: for one of your own there are the relations above.

## What is in this folder

- [Spec 062](specs/062-compression/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Compression/` is its library, `Compression`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

## The library

| Format | Module | What decodes it |
|---|---|---|
| DEFLATE (RFC 1951) | `Compression.Deflate.Inflate` | `Deflate.decode`, with a text that both sides know before it |
| zlib (RFC 1950) | `Compression.Zlib` | `Zlib.decode`, with preset dictionaries |
| gzip (RFC 1952) | `Compression.Gzip` | `Gzip.decode` for one member, `Gzip.decodeFile` for all of a file; `Gzip.headerOf` for what a member's header says |
| Brotli (RFC 7932) | `Compression.Brotli.Stream` | `Brotli.decode`, with the LZ77 dictionary and, by a rule, the large windows of RFC 9841 |
| LZW as GIF has it (GIF89a, appendix F) | `Compression.Lzw.Expand` | `Lzw.decode`, with the minimum code size of an image, the codes of its data sub-blocks, put together, and how many values it has; `Lzw.expand` gives the table too, which the next image of a file begins with in Firefox |
| Zstandard (RFC 8878) | `Compression.Zstd.Frame` | `Zstd.decode` for one frame, `Zstd.decodeFrames` for all of a file, with a `Dictionary`; `Zstd.skippables` finds the skippable frames of a file; `Zstd.codingLimits` are those of the content coding (RFC 9659) |
| The content codings of HTTP (RFC 9110 §8.4.1, RFC 9659, RFC 9842) | `Compression.Coding` | `Coding.decode`, with the names of the codings as the header has them, and the dictionary for `dcb` and `dcz`; `Compression.DictionaryCoding` has the two codings with a dictionary by themselves |
| What a browser's `CompressionStream` writes and its `DecompressionStream` reads, in zlib's three formats, and what Firefox's writes and reads in `brotli`; what each throws for a name and a chunk that it doesn't take | `Compression.Encoders.Chromium`, `Compression.Encoders.Firefox`, `Compression.Encoders.WebKit`, `Compression.Decoders.Chromium`, `Compression.Decoders.Firefox`, `Compression.Decoders.WebKit`, `Compression.Encoders.Given` | `compress`, `compressBrotli`, `decompress` and `decompressBrotli`, with the chunks that a page writes; `lookedUp` and `checked` |
| CRC-32, Adler-32 | `Compression.Crc32`, `Compression.Adler32` | `of`, and `update` for the next piece |
| XXH32, XXH64, XXH3-64, XXH3-128 | `Compression.XxHash.Digest` | `digest32`, `digest64`, `digest3` and `digest128`, with a seed or a secret; `Algorithm.update` for the next piece |

`{ window := some n }` refuses a stream that asks for a window of more than `n` bytes.

**What the texts print is what runs.** `cargo xtask gen` reads all that RFC 1950, RFC 1951, RFC 1952, RFC 7932, RFC 8878 and RFC 9659 say formally, and writes it into `Compression/Gen/`: the fields of every header with their bits and bytes, the numbers in sentences, the tables of codes and lengths, the C code (Adler-32, CRC-32, the codes for given lengths, Brotli's transforms and its trivial compressor), the formulas and the pseudocode, Brotli's static dictionary with its transformations and context tables, and the examples, which `Compression/TextsTest.lean` runs. It refuses a text of which it has not read a formal paragraph, or left it out with a reason. The decoders are written from the prose, section by section, with the sentences quoted that each definition does. `cargo xtask coverage Compression` counts the sections.

A dictionary for Zstandard is `Zstd.Dictionary.of bytes`, which is one with tables if the bytes begin like one, and raw content otherwise, or `Zstd.Dictionary.raw bytes`, which is always raw content.

A format is the reading of one element (`Format.next`), and one loop runs them all. What holds for every format is proved about that loop, in `Compression/Decode.lean`: a stream is exactly the bytes that are used, whatever follows them; fewer bytes ask for more; an error stays (`Faithful`); a decoder goes on from where it stopped (`Format.runFrom`, `Stop.goOn`); and a limit stops a stream exactly when it says more than that, or asks for a larger window (`Format.Obeys`). A file of several streams comes to what they do, each decoded by itself (`FaithfulToFiles`, in `Compression/Files.lean`). `Compression/WrongTest.lean` and its siblings for LZW and Zstandard have decoders that these statements refuse.

## Where decoders and texts part

- What a text means where it contradicts itself, or where nobody does as it says, is a correction: [DIFFERENCES.md](../../DIFFERENCES.md#compression-formats) lists them, each with a page in [docs/spec-issues/](../../docs/spec-issues/README.md) that has the sentences, a stream and what every decoder does with it. For each erratum among them, `compression/vectors` has a stream in which it matters (`errata`).
- What the reference decoders and the browsers do otherwise than the texts is in [docs/disagreements.md](../../docs/disagreements.md#rfc-1951-deflate), with a case for each in `tests/profiles/`. `rules` says which is meant: `.standard` is the text, `.zlib` and `.reference` are the programs of their authors, and for GIF `.wuffs`, `.firefox` and `.webkit` the browsers.
- What the texts leave open is in [docs/open-points.md](../../docs/open-points.md#compressed-formats).

**The reference decoder of Zstandard has two ways to decode**, and `Rules.reference` is what it does with input in pieces. When all of a frame is there at the first call, the frame says its content's size, and the output has room for it, it decodes the frame at once, with fewer checks: the cases `rfc8878/window-above-128-MB` and `rfc8878/dictionary-after-the-window` have what that changes. **What a browser does can depend on more than the body**, and each such thing is a field of its rules that you can set (`Coding.Rules`): `comesWhole`, whether all of a body is there when the decoder begins, which the network decides, and the same body was seen to go both ways; `reference.rawPiece`, in what pieces a Raw_Block of Zstandard comes; `comesFirst`, how much of a body WebKit reads together with the head of its response; and `isFast`, whether the processor has what the fast loop of Zstandard needs, which lets some damaged literals through. A comparison takes every answer that the network can bring about. Chromium has the rules of the reference decoder before its version 1.6 (`Zstd.Rules.before16`), Firefox those of 1.6, and their room for a frame decoded at once differs: 64 KB in Chromium, 128 KB in Firefox.

## Checking

To check it alone, from the root of the repository:

```
cargo xtask full-check --cycle --sub-project compression
```

What it is checked against:

```
cargo xtask conformance compression/vectors
cargo xtask conformance compression/encoders
cargo xtask conformance compression/corpora
cargo xtask conformance compression/words
cargo xtask conformance compression/written
cargo xtask conformance compression/messages
cargo xtask conformance compression/xxhash
cargo xtask conformance compression/shared
cargo xtask conformance compression/dictionary-codings
cargo xtask differential compression/node
cargo xtask differential compression/messages
cargo xtask differential compression/xxhash
cargo xtask differential compression/brotli
cargo xtask differential compression/mbrotli
cargo xtask differential compression/chromium
cargo xtask differential compression/firefox
cargo xtask differential compression/webkit
```

`shared` has what others publish of shared Brotli (RFC 9841), and `dictionary-codings` web-platform-tests' bodies in `dcb` and `dcz`. The comparison `brotli` gives dictionaries and streams to Brotli's own C, and `mbrotli` files in the framing format to mbrotli, the only program that is known to read them. Both are compiled from their pinned sources, with `CC` or `cc`, and with cargo.

The comparisons with the browsers start the pinned Chromium, Firefox or WebKit with an empty profile, a page from a server of their own, and ask it what it gets of streams in `DecompressionStream` and of bodies in content codings, one coding or several, with a dictionary in `dcb` and `dcz`, right and damaged; the library answers by that browser's rules. Firefox offers dictionaries only to a page over TLS, so the pinned Node stands in front of the server with a certificate of its own tests, which the profile is told to trust. Before it compares, each holds its browser to every case of `tests/profiles/` that says what that browser does. For a body a browser gives no error and no number of used bytes, only all of the output or a failure, so that is what is compared. For a stream it gives a piece after the other and says what is wrong: in Chromium and WebKit the page writes its chunks and compares what comes out for each, of `CompressionStream` too, with the encoders and decoders that are written here after the sources of these browsers.

`vectors` are streams that others publish with what is right: the examples of RFC 7692 and those of zlib's, Brotli's, Wuffs' and Zstandard's own tests. It also has frames of Zstandard at the edges of what is allowed (`edges`), whose results the reference decoder gives. `encoders` are streams that the encoders of the pinned Node write, at every level, with every other setting at one or two levels, and with each kind of flush; for each window up to 256 KiB there are texts as large as it, one byte larger, and one whose bytes come again after as many as each encoder copies from at most, and after one more. `corpora` are the same for the texts of Brotli's and Zstandard's tests, with the dictionaries that the latter have, and for the windows up to 16 MiB; the one with more than a megabyte, `bb.binast`, only has every level and every large window. `words` is every word of Brotli's static dictionary with each of its 121 transformations. The comparison writes streams of its own, damages them, and asks Node's decoders and these how they end, after which byte, and with what output; it keeps what differs in `target/differential/compression/node/`, for `--case`. A stream that was not damaged also has to decode to what it was written from. What the reference decoders do otherwise than the texts are rules of the library too (`.zlib` and `.reference`), so the comparison finds nothing that differs for a reason of theirs. `crates/compression-tests/` has all of them, and `crates/compression-tables/` writes the generated tables.
