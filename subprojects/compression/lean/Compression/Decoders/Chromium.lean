import Compression.Decoders.Inflate

/-!
# `DecompressionStream` in Chromium

`decompression_stream.cc` and `inflate_transformer.cc` of the pinned Chromium. What comes out for a chunk are pieces of 65,536 bytes and one with the rest. When a call of zlib fails, the pieces of the calls before it come out, and what that
call itself has written is lost.

It follows these files of Chromium 159.0.8154.112, in `third_party/blink/renderer/modules/compression`:
<https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/compression/decompression_stream.cc>,
<https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/compression/inflate_transformer.cc>.
-/

namespace Compression.Decoders.Chromium

open Encoders (StreamFormat)

variable {σ ε : Type}

/-- `InflateTransformer::kBufferSize` -/
def bufferSize : Nat := 65536

def junkFound : String := "Junk found after end of compressed data."

/-- What is thrown for an error of zlib. -/
def notValid : (message : Option String) → String
  | some message => s!"The compressed data was not valid: {message}."
  | none => "The compressed data was not valid."

/-- The loop of `InflateTransformer::Inflate`, with `EnqueueBuffers` for what it has collected: `inflate` for a buffer after the other, until one is not full. -/
@[specialize] def inflate (F : Inflates σ ε) (z : Stream σ) (isLast : Bool) (pieces : List ByteArray) : Given × Stream σ :=
  let before := F.work z
  let { stream := z, written, says } := F.inflate z isLast bufferSize
  match says with
  | .error e => ({ pieces := pieces.reverse, failed := notValid (F.message e) }, z)
  | .streamEnd => ({ pieces := (put written pieces).reverse, failed := if 0 < z.left then some junkFound else none }, z)
  | .ok | .bufError =>
    let pieces := put written pieces
    if _h : written.size = bufferSize ∧ Encoders.Zlib.IsLess (F.work z) before then inflate F z isLast pieces else ({ pieces := pieces.reverse }, z)
termination_by F.work z
decreasing_by all_goals exact _h.2

/-- `InflateTransformer::Transform`. `reached_end_` is that the stream is done. -/
@[specialize] def transform (F : Inflates σ ε) (z : Stream σ) (chunk : ByteArray) : Given × Stream σ :=
  if z.isDone && !chunk.isEmpty then ({ failed := some junkFound }, z) else inflate F (z.feed chunk) false []

/-- `InflateTransformer::Flush` -/
@[specialize] def flush (F : Inflates σ ε) (z : Stream σ) : Given :=
  let (own, z) := inflate F (z.feed .empty) true []
  if own.failed.isNone && !z.isDone then { own with failed := some "Compressed input was truncated." } else own

/-- spec 062 FR5: what `DecompressionStream` gives for the chunks that a page writes: for each of them, up to the one with which it fails, and for the end. -/
def decompress (format : StreamFormat) (chunks : List ByteArray) : List Given :=
  format.inflates fun F => through (transform F) (flush F) chunks { state := F.format.start }

end Compression.Decoders.Chromium
