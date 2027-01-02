/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox-compression/162.0.2/LICENSE.md`. -/
import Compression.Brotli.Stream
import Compression.Decoders.Firefox

/-!
# `DecompressionStream("brotli")` in Firefox

`FormatBrotli.cpp` and `BaseAlgorithms.cpp` of the pinned Firefox, with its copy of Brotli's decoder, which takes what the reference decoder takes (`Brotli.Rules.reference`): it differs from Brotli 1.2.1 only where a
dictionary is attached, which a page can't do, and a page gets no large window.

Each chunk goes to `BrotliDecoderDecompressStream` with room for 16,384 bytes, again while `BrotliDecoderHasMoreOutput` says that more waits. The decoder gives out what it has when it needs more input, when its ring buffer is full, and at
the end, as much as there is room for; where there is no room it stops. So what comes out for a chunk is all that its input decodes to, in pieces of 16,384 bytes and one with the rest; and when a call fails, nothing of the chunk.

A meta-block whose commands go beyond its length fails in two ways there. The decoder takes the literals of the command first, and the copy, and finds that it went too far at the end of the meta-block (`BLOCK_LENGTH_2`), or, before
that, when it gives out what it has (`BLOCK_LENGTH_1`): because the input ends, or because its ring buffer is full. That one is as large as the window, or smaller while the output is (`BrotliCalculateRingBufferSize`).

It follows these files of Firefox, at the commit that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/dom/compression/BaseAlgorithms.cpp>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/dom/compression/FormatBrotli.cpp>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/include/brotli/decode.h>.
-/

namespace Compression.Decoders.Firefox

/-- The ring buffer of the decoder: its size, and that of the window, which it doesn't grow beyond. -/
structure Ring where
  size : Nat := 0
  window : Nat := 0
deriving Repr, DecidableEq

/-- `BrotliCalculateRingBufferSize`, at a meta-block of `length` bytes after `out` of them: the smallest power of two that holds all of that, and 1,024 bytes at
least, as the window isn't reached. -/
def Ring.grow (r : Ring) (window out length : Nat) : Ring :=
  if r.size = window ∧ 0 < window then r
  else
    let least := max (if r.size = 0 then 1024 else r.size) ((if r.size = 0 then 0 else out) + length)
    { size := (List.range 32).foldl (fun size _ => if least ≤ size / 2 then size / 2 else size) window, window }

/-- Where in it the byte after `out` bytes goes: it begins again only once it is as large as the window. -/
def Ring.place (r : Ring) (out : Nat) : Nat := if r.size = r.window then out % r.window else out

/-- The window of a header, as the decoder has it: `1 << window_bits`. -/
def windowOf (w : Brotli.Window) : Nat := w.size + 16

/-- How many of the literals of a command the input has, after a command that is too long for its meta-block (`ProcessCommandsInternal`). -/
def literalsThere (data : ByteArray) : (fuel count pos : Nat) → (out : ByteArray) → Brotli.State → Nat
  | 0, count, _, _, _ => count
  | fuel + 1, count, pos, out, .literal m more length distance =>
    match Brotli.literal .reference m more length distance out data pos with
    | .ok (.more p s) pos => literalsThere data fuel (count + 1) pos (p.add out) s
    | _ => count
  | _ + 1, count, _, _, _ => count

/-- Which of its two names the decoder gives a command that is too long for its meta-block, when it is at `s` after `out`: it found it when it gave out what it
had (`BLOCK_LENGTH_1`), or at the end of the meta-block (`BLOCK_LENGTH_2`). -/
def isFoundAtTheEnd (data : ByteArray) (ring : Ring) (out : ByteArray) (pos : Nat) : Brotli.State → Bool
  | .command m =>
    -- The command again, in a meta-block that is long enough for it: how many literals it has, and how many of them there are.
    match Brotli.command .reference { m with left := 2 ^ 32 } data pos with
    | .ok (.more _ (.literal m' more length distance)) pos' =>
      let there := literalsThere data (more + 1) 0 pos' out (.literal m' more length distance)
      ring.place out.size + there < ring.size ∧ there = more + 1
    | _ => true
  | .copy m length distance isLast =>
    match Brotli.copy .reference .empty { m with left := 2 ^ 32 } length distance isLast out data pos with
    | .ok (.more p _) _ => ring.place out.size + p.size < ring.size
    | _ => true
  | _ => true

/-- What the decoder calls an error (`BrotliDecoderErrorString`), by the names of `BROTLI_DECODER_ERROR_CODES_LIST` in `decode.h`. The three that are about what a
stream has and doesn't use never come by `Brotli.Rules.reference`: the decoder doesn't look. -/
def errorName (isAtTheEnd : Bool) : Brotli.Error → String
  | .windowBits => "_ERROR_FORMAT_WINDOW_BITS"
  | .reserved => "_ERROR_FORMAT_RESERVED"
  | .metadataLength => "_ERROR_FORMAT_EXUBERANT_META_NIBBLE"
  | .metaBlockLength => "_ERROR_FORMAT_EXUBERANT_NIBBLE"
  | .padding => "_ERROR_FORMAT_PADDING_1"
  | .lastPadding => "_ERROR_FORMAT_PADDING_2"
  | .symbolRange => "_ERROR_FORMAT_SIMPLE_HUFFMAN_ALPHABET"
  | .symbolTwice => "_ERROR_FORMAT_SIMPLE_HUFFMAN_SAME"
  | .codeLengthSpace => "_ERROR_FORMAT_CL_SPACE"
  | .codeSpace => "_ERROR_FORMAT_HUFFMAN_SPACE"
  | .contextMapRepeat => "_ERROR_FORMAT_CONTEXT_MAP_REPEAT"
  | .unusedTree | .unusedBlockType | .sameBlockType => "_ERROR_UNREACHABLE"
  | .blockSwitch => "_ERROR_FORMAT_BLOCK_SWITCH"
  | .tooLong => if isAtTheEnd then "_ERROR_FORMAT_BLOCK_LENGTH_2" else "_ERROR_FORMAT_BLOCK_LENGTH_1"
  | .distance => "_ERROR_FORMAT_DISTANCE"
  | .dictionaryEnd => "_ERROR_COMPOUND_DICTIONARY"
  | .wordLength => "_ERROR_FORMAT_DICTIONARY"
  | .transform => "_ERROR_FORMAT_TRANSFORM"

/-- Where the decoder is between two chunks. -/
structure Brotli where
  /-- All of the input so far, how far it has been read, in bits, and what it decodes to. -/
  data : ByteArray := .empty
  pos : Nat := 0
  out : ByteArray := .empty
  state : Compression.Brotli.State := .start
  ring : Ring := {}
  /-- How much of the output has come out. -/
  given : Nat := 0
  /-- `mObservedStreamEnd` -/
  isDone : Bool := false

/-- Why the decoder stops. -/
inductive BrotliStop where
  | input
  | done
  | error (name : String)

/-- The decoder on all of the input that there is, element by element as `Format.run` goes, with its ring buffer as each meta-block begins. -/
def Brotli.run (data : ByteArray) : (fuel pos : Nat) → (out : ByteArray) → Compression.Brotli.State → Ring → BrotliStop × Nat × ByteArray × Compression.Brotli.State × Ring
  | 0, pos, out, s, ring => (.input, pos, out, s, ring)
  | fuel + 1, pos, out, s, ring =>
    match Compression.Brotli.next .reference .empty s out data pos with
    | .needsInput => (.input, pos, out, s, ring)
    | .error e => (.error (errorName (e = .tooLong && isFoundAtTheEnd data ring out pos s) e), pos, out, s, ring)
    | .ok (.last p) pos' => (.done, pos', p.add out, s, ring)
    | .ok (.more p s') pos' =>
      let ring := match s, s' with
        | .header w _, .command m => ring.grow (windowOf w) out.size m.left
        | .header w _, .uncompressed _ _ more => ring.grow (windowOf w) out.size (more + 1)
        | _, _ => ring
      Brotli.run data fuel pos' (p.add out) s' ring

/-- Some bytes in pieces of 16,384 bytes and one with the rest, as they come out of the loop of `BrotliDecompressionStreamAlgorithms::Decompress`. -/
def inPieces (bytes : ByteArray) : List ByteArray := (List.range ((bytes.size + bufferSize - 1) / bufferSize)).map fun i => bytes.extract (bufferSize * i) (bufferSize * (i + 1))

/-- `DecompressionStreamAlgorithms::TransformCallbackImpl` with `BrotliDecompressionStreamAlgorithms::Decompress`: what a chunk gives, and then the error about
bytes behind the end, if there are any. -/
def Brotli.transform (z : Brotli) (chunk : ByteArray) : Given × Brotli :=
  let behind := "Unexpected input after the end of stream"
  if z.isDone then (if chunk.isEmpty then ({}, z) else ({ failed := some behind }, z))
  else
    let data := z.data ++ chunk
    let fuel := (Compression.Brotli.format .reference .empty).budget (8 * data.size - z.pos) z.state + 1
    let (why, pos, out, state, ring) := Brotli.run data fuel z.pos z.out z.state z.ring
    let z' := { z with data, pos, out, state, ring, given := out.size }
    let pieces := inPieces (out.extract z.given out.size)
    match why with
    | .error name => ({ failed := some s!"Brotli decompression error: {name}" }, z')
    | .input => ({ pieces }, z')
    | .done => ({ pieces, failed := if (pos + 7) / 8 < data.size then some behind else none }, { z' with isDone := true })

/-- `FlushCallbackImpl`: nothing more comes out, for all that the input had has come out with the last chunk. -/
def Brotli.flush (z : Brotli) : Given := if z.isDone then {} else { failed := some "The input is ended without reaching the stream end" }

/-- spec 062 FR5: what `DecompressionStream("brotli")` gives for the chunks that a page writes: for each of them, up to the one with which it fails, and for the end. -/
def decompressBrotli (chunks : List ByteArray) : List Given := through Brotli.transform Brotli.flush chunks {}

end Compression.Decoders.Firefox
