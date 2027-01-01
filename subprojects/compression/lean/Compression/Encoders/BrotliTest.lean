import Compression.Crc32
import Compression.Encoders.ChromiumTest
import Compression.Encoders.Firefox

/-!
# Tests of what `CompressionStream("brotli")` writes in Firefox

What is expected was written by the pinned Brotli, compiled from its sources, with the calls that Firefox makes. `cargo xtask differential compression/firefox` holds the browser itself to these functions, with texts that nobody wrote. Most of it is a program's work and
not the kernel's, since costs are numbers of binary64.
-/

namespace Compression.Encoders.BrotliTest

open ChromiumTest (noise)

/-- What comes out for some chunks, as one. -/
def all (chunks : List ByteArray) : ByteArray := (Firefox.compressBrotli chunks).flatten.foldl (· ++ ·) .empty

/-- spec 062 FR17: small texts: nothing, literals without a code, and words of the dictionary with their transformations. -/
def small_texts : Bool :=
  [("", "3b"), ("a", "0b00806103"), ("aa", "8b0080616103"), ("hello hello hello hello", "1b1600f88d946ede445586966c206f214f1ce038"),
    ("The quick brown fox jumps over the lazy dog. The quick brown fox jumps over the lazy dog, and the other dog.",
      "1b6b00702c0e78d3d0955d9710bb172ba9cad092cc8cad415ce6f236c8199e9e0a7b738c03e6db06d99f6870191c7264e7b48589c7d5117245691a1ee7ce3e8dc57e20a800")].all
    fun (text, bytes) => hex? bytes == some (all [text.toUTF8])

#guard small_texts

/-- spec 062 FR17: the chunks make no difference to the bytes: they come at the end, in pieces of 16,384 bytes and a last one with the rest. What is like noise is stored, with four bytes more. -/
def pieces_come_at_the_end : Bool :=
  let sizes (chunks : List ByteArray) := (Firefox.compressBrotli chunks).map (·.map (·.size))
  sizes [noise.extract 0 10000, .empty, noise.extract 10000 40000] == [[], [], [], [16384, 16384, 7236]] && sizes [] == [[1]] && all [noise.extract 0 10000, noise.extract 10000 40000] == all [noise] &&
  let d := Brotli.decode (all [noise])
  d.output == noise && d.ended == .done && d.used == 40004

#guard pieces_come_at_the_end

/-- spec 062 FR17: what waits from the meta-blocks before makes no difference to one: a chunk of more than 2²⁰ literals ends several, and all but the first were stored, since everything that waited was held against the size of one. -/
def meta_blocks_are_measured_by_themselves : Bool :=
  let text := "hello hello hello hello".toUTF8
  let after (out : Zlib.Bits) := ((({ out } : Brotli.Stream).feed Firefox.dictionary.get text (text.size + 1) 0).finish Firefox.dictionary.get)
  let before := noise.extract 0 1000
  after (.send { bytes := before } 11 4) == before ++ after (.send {} 11 4) && (after (.send {} 11 4)).size < text.size

#guard meta_blocks_are_measured_by_themselves

/-- A text of some thousand bytes, in which nearly everything comes again and the rest changes its kind: words, numbers, and bytes that count up. -/
def mixed : ByteArray :=
  let words := ["the ", "government ", "International", " of the ", "world", "Language", " information", ", and ", "http://www.", "\n"]
  let text := String.join ((List.range 400).map fun i => words.getD (i * i % 97 % 10) "" ++ if i % 7 = 0 then toString (i * i) else "")
  let count : ByteArray := ⟨(Array.range 3000).map fun i => (i * i / 64).toUInt8⟩
  text.toUTF8 ++ count ++ text.toUTF8.extract 100 1500 ++ count.extract 0 900

/-- spec 062 FR17: several block types and contexts, distances with other parameters, and copies over many lengths: what is written for a longer text has as many bytes as from the pinned Brotli, and the same CRC-32, and decodes to the text. -/
def longer_texts : Bool :=
  let stream := all [mixed]
  let d := Brotli.decode stream
  stream.size == 3292 && Crc32.of stream == 4272419946 && d.output == mixed && d.ended == .done && d.used == stream.size

#guard longer_texts

end Compression.Encoders.BrotliTest
