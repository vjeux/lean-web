/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox-compression/162.0.2/LICENSE.md`. -/
import Compression.Decoders.Inflate

/-!
# `DecompressionStream` in Firefox, for zlib's formats

`DecompressionStream.cpp` and `FormatZlib.cpp` of the pinned Firefox. What comes out for a chunk are pieces of up to 16,384 bytes, and nothing at all when a call of zlib fails, whatever the calls before it have written. Its zlib is zlib-rs, whose
`inflate` stops where that of zlib does. It says the same too, but not of an error that its fast loop has found: `inflate` goes on after that one, and finds the stream in a bad state.

It follows these files of Firefox, at the commit that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/dom/compression/DecompressionStream.cpp>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/dom/compression/FormatZlib.cpp>.
-/

namespace Compression.Decoders.Firefox

open Encoders (StreamFormat)

variable {σ ε : Type}

/-- `DecompressionStreamAlgorithms::kBufferSize` -/
def bufferSize : Nat := 16384

/-- How much of the input had been looked at before a call. -/
def begin (z : Stream σ) : Nat := z.data.size - z.left

/-- Whether the call before has begun with the next element: it has read the code of a length, and needed more input behind it, or room for the copy. -/
@[specialize] def isBegun (F : Inflates σ ε) (z : Stream σ) : Bool :=
  z.given = z.out.size && match F.body? z.state with
    | some (.coded codes _) => match (codes.literals.read : Reader ε (Option Nat)) (z.data.extract 0 (begin z)) z.pos with
      | .ok (some value) _ => 256 < value
      | _ => false
    | _ => false

/-- Whether the error with which a call ends was found in the fast loop (`inflate_fast_help`), which goes from the first element on that has 15 bytes of input behind its beginning and room for 260 more, but for one that was begun in the
call before. Each time round it reads one element, or two or three when the first ones are literals whose codes have no more than the 10 bits of its first table (`len_table.bits`). `left` is how many more it reads before it looks again whether
there is enough. -/
@[specialize] def isInFastLoop (F : Inflates σ ε) (data : ByteArray) (begin most : Nat) : (fuel pos : Nat) → (out : ByteArray) → σ → (left : Nat) → (isBegun : Bool) → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, pos, out, s, left, isBegun =>
    let isEnough := 15 ≤ data.size - max begin ((pos + 7) / 8) && out.size + 260 ≤ most
    let isFast := F.body? s matches some (.coded ..) && !isBegun && (0 < left || isEnough)
    match F.format.next s out data pos with
    | .error _ => isFast
    | .ok (.more p s') pos' =>
      let isShort := isFast && p matches .byte _ && pos' - pos ≤ 10
      isInFastLoop F data begin most fuel pos' (p.add out) (F.format.settle s') (if !isShort then 0 else if left = 0 then 2 else left - 1) false
    | _ => false

/-- What is said of an error with which a call of `inflate` ends, for the stream before it. -/
@[specialize] def said (F : Inflates σ ε) (z : Stream σ) (e : ε) : String :=
  let fuel := F.format.budget (8 * z.data.size - z.pos) z.state + 1
  let isFast := isInFastLoop F z.data (begin z) (z.given + bufferSize) fuel z.pos z.out z.state 0 (isBegun F z)
  match if isFast then some "repeated call with bad state" else F.message e with
  | some message => s!"The input data is corrupted: {message}"
  | none => "The stream needs a preset dictionary but such setup is unsupported"

/-- The loop of `ZLibDecompressionStreamAlgorithms::Decompress`: `inflate` for a buffer after the other, until one is not full or the stream ends; or what is thrown. The last piece is the first here. -/
@[specialize] def decompressZlib (F : Inflates σ ε) (z : Stream σ) (isLast : Bool) (pieces : List ByteArray) : Except String (List ByteArray) × Stream σ :=
  let before := z
  let { stream := z, written, says } := F.inflate z isLast bufferSize
  match says with
  | .error e => (.error (said F before e), z)
  | .streamEnd => (.ok (put written pieces), z)
  | .ok | .bufError =>
    if _h : written.size = bufferSize ∧ Encoders.Zlib.IsLess (F.work z) (F.work before) then decompressZlib F z isLast (put written pieces) else (.ok (put written pieces), z)
termination_by F.work z
decreasing_by exact _h.2

/-- `DecompressionStreamAlgorithms::TransformCallbackImpl` and `FlushCallbackImpl`, with `Enqueue`: what there is comes out before the error about what is behind the end, or about an end that isn't there. `mObservedStreamEnd` is that the
stream is done. -/
@[specialize] def callback (F : Inflates σ ε) (z : Stream σ) (isLast : Bool) : Given × Stream σ :=
  match decompressZlib F z isLast [] with
  | (.error message, z) => ({ failed := some message }, z)
  | (.ok pieces, z) =>
    let failed := if isLast then if z.isDone then none else some "The input is ended without reaching the stream end"
      else if z.isDone && 0 < z.left then some "Unexpected input after the end of stream" else none
    ({ pieces := pieces.reverse, failed }, z)

/-- spec 062 FR5: what `DecompressionStream` gives for the chunks that a page writes, for each up to the one with which it fails, and for the end. -/
def decompress (format : StreamFormat) (chunks : List ByteArray) : List Given :=
  format.inflates fun F => through (fun z chunk => callback F (z.feed chunk) false) (fun z => (callback F (z.feed .empty) true).1) chunks { state := F.format.start }

end Compression.Decoders.Firefox
