import Compression.Decoders.Inflate
import Compression.Encoders.WebKit

/-!
# `DecompressionStream` in WebKit

`DecompressionStreamDecoder.cpp` and `ZStream.cpp` of the pinned WebKit. What comes out for a chunk is one piece. When a call of zlib fails, nothing comes out for this chunk, whatever the calls before it have written. When a room is full and
the input has been read, what waits comes with the next chunk, or at the end.

It follows these files of WebKit, at the commit that `external.toml` has:
<https://github.com/WebKit/WebKit/blob/d90afc05b2e541c8ea55c2e74e6a71e940c34a6c/Source/WebCore/Modules/compression/DecompressionStreamDecoder.cpp>,
<https://github.com/WebKit/WebKit/blob/d90afc05b2e541c8ea55c2e74e6a71e940c34a6c/Source/WebCore/Modules/compression/ZStream.cpp>.
-/

namespace Compression.Decoders.WebKit

open Encoders (StreamFormat)
open Encoders.WebKit (leastRoom mostRoom)

variable {σ ε : Type}

/-- What a chunk comes to: all that was written for it, and whether there were bytes behind the end of the stream (`didDetectExtraBytes`); or what is thrown. -/
inductive Decompressed where
  | bytes (all : ByteArray) (hasExtra : Bool)
  | failed (message : String)

/-- The loop of `DecompressionStreamDecoder::decompressZlib`: `inflate` with ever larger rooms, until all of the input has been read (`didInflateFinish`). -/
@[specialize] def decompressZlib (F : Inflates σ ε) (z : Stream σ) (isLast : Bool) (room : Nat) (all : ByteArray) : Decompressed × Stream σ :=
  let before := F.work z
  let { stream := z, written, says } := F.inflate z isLast room
  let all := all ++ written
  match says with
  -- `didInflateFail`
  | .error _ => (.failed "Failed to Decode Data.", z)
  -- `didInflateContainExtraBytes`
  | .streamEnd => (.bytes all (0 < z.left), z)
  | .ok | .bufError =>
    -- `didInflateIncompleteInput`: with `Z_FINISH` it is `Z_BUF_ERROR` whenever it isn't the end.
    if isLast then (.failed "Incomplete compressed input.", z)
    else if _h : 0 < z.left ∧ Encoders.Zlib.IsLess (F.work z) before then decompressZlib F z isLast (if room < mostRoom then 2 * room else room) all
    else (.bytes all false, z)
termination_by F.work z
decreasing_by exact _h.2

/-- `DecompressionStreamDecoder::decode` and `flush`, and what the script in `DecompressionStream.js` does with them: what there is comes out before the error about bytes behind the end. -/
@[specialize] def decode (F : Inflates σ ε) (z : Stream σ) (isLast : Bool) : Given × Stream σ :=
  match decompressZlib F z isLast leastRoom .empty with
  | (.failed message, z) => ({ failed := some message }, z)
  | (.bytes all hasExtra, z) => ({ pieces := put all [], failed := if hasExtra then some "Extra bytes past the end." else none }, z)

/-- spec 062 FR5: what `DecompressionStream` gives for the chunks that a page writes: for each of them, up to the one with which it fails, and for the end. -/
def decompress (format : StreamFormat) (chunks : List ByteArray) : List Given :=
  format.inflates fun F => through (fun z chunk => decode F (z.feed chunk) false) (fun z => (decode F (z.feed .empty) true).1) chunks { state := F.format.start }

end Compression.Decoders.WebKit
