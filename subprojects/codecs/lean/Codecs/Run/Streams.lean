import Codecs.Av1.Tiles
import Codecs.H264.Check
import Codecs.H264.Color
import Codecs.H264.Held
import Codecs.Run.Counted
import Codecs.Vp8.Decode
import Codecs.Vp9.Decode
import Crypto.Hash.Function
import Protocol.Batch

/-!
# Streams, decoded

The answers to the suites of codecs. `{"codec": "av1", "pieces": ["<hexadecimal digits>", …]}` asks for a stream, whose pieces are given to the decoder one
after the other, and may say

* `"framing": "delimited"`, for units with their lengths (Annex B);
* `"point"`, the number of the operating point, and `"layers": "all"` or `"highest"`;
* `"grain": false`, and `"rules": "libraries"`, for what libaom and dav1d do otherwise than the text;
* `"samples"`, the most samples of a frame, and `"frames"`, how many frames are asked for;
* `"first"`, a number in the place of 0 for the variables that are asked before anything has set them (docs/spec-issues/av1-first-values.md).

The answer is `{"ended": …, "frames": …, "md5": …}`: how the first piece ended that did not end well, or `done`; how many frames were shown; and MD5 of all their
samples, plane after plane, two bytes for each when it has more than 8 bits.
-/

namespace Codecs.Run

open Protocol

/-- How a decoder ended, in one word with dots. -/
def ending {ε : Type} (name : ε → String) : End ε → String
  | .done => "done"
  | .needsInput => "needsInput"
  | .error e => s!"error.{name e}"
  | .limit which => s!"limit.{which}"
  | .unsupported what => s!"unsupported.{what}"

/-- The digest of some bytes, in hexadecimal digits: MD5, as most test vectors have it, or another one. -/
def sum (bytes : ByteArray) (by_ : Crypto.Hash := .md5) : String :=
  (by_.digest bytes).foldl (init := "") fun out b => (out.push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))

namespace Av1

open Codecs.Av1

def nameOf : Error → String
  | .refused f => s!"refused.{f}"
  | .undefined f => s!"undefined.{f}"

/-- Decode the pieces up to the first one that does not end well, or until there are so many frames. -/
def all (framing : Framing) (most : Nat) : List ByteArray → State → (frames : Nat) → (samples : ByteArray) → String × Nat × ByteArray
  | [], _, frames, samples => ("done", frames, samples)
  | piece :: rest, s, frames, samples =>
    let d := decode piece s framing
    let own := d.output.2.take (most - frames)
    let frames := frames + own.length
    let samples := own.foldl (init := samples) fun out frame => frame.planes.foldl (init := out) fun out p => p.bytes frame.bitDepth out
    if frames ≥ most then ("done", frames, samples)
    else if d.ended = .done then all framing most rest d.output.1 frames samples
    else (ending nameOf d.ended, frames, samples)

/-- What `readings.txt` gives a first value, as the text does not. -/
def unset : List String := ["OperatingPointIdc", "RefFrameId", "RefOrderHint", "OrderHints"]

/-- A decoder whose variables begin with another number where the text says none. -/
def beginning (first : Nat) (s : State) : Except String State := do
  let l ← linked
  let own ← unset.foldlM (init := s.own) fun own x => (l.set x first own).elim (throw s!"no variable `{x}`") pure
  return { s with own }

def answer (request : Json) (pieces : List ByteArray) : Except String (String × Nat × ByteArray) := do
  let framing ← match ← request.getD "framing" Json.str? "plain" with
    | "plain" => pure Framing.plain
    | "delimited" => pure .delimited
    | other => throw s!"no framing `{other}`"
  let layers ← match ← request.getD "layers" Json.str? "highest" with
    | "highest" => pure Layers.highest
    | "all" => pure .all
    | other => throw s!"no layers `{other}`"
  let rules ← match ← request.getD "rules" Json.str? "text" with
    | "text" => pure ({} : Rules)
    | "libraries" => pure .libraries
    | other => throw s!"no rules `{other}`"
  let operatingPoint ← request.getD "point" Json.nat? 0
  let grain ← request.getD "grain" Json.bool? true
  let limits : Limits := { samples := ← request.getD "samples" Json.nat? ({} : Limits).samples }
  let most ← request.getD "frames" Json.nat? (2 ^ 32)
  let s := start { operatingPoint, layers, grain } rules limits
  let s ← match ← request.getD "first" Json.nat? 0 with
    | 0 => pure s
    | first => beginning first s
  return all framing most pieces s 0 .empty

/-- What a stream does not keep to, and what its level and the model of a decoder say of each of its operating points. -/
def checked (data : ByteArray) (framing : Framing) : Json :=
  let all := reports data framing
  let r := together all
  let ended := match r.ended with
    | .done => "done"
    | .needsInput => "needsInput"
    | .error (.refused f) => s!"error.refused.{f}"
    | .error (.undefined f) => s!"error.undefined.{f}"
    | .limit name => s!"limit.{name}"
    | .unsupported what => s!"unsupported.{what}"
  let points := (pointsOf all).map fun s => .obj [
    ("point", .num s.point), ("level", .num s.own.level), ("frames", .num s.groups.length), ("problems", .arr ((Levels.problems s.own).map .str)),
    ("model", match Model.problems s with | some all => .arr (all.map .str) | none => .null)]
  .obj [("ended", .str ended), ("problems", .arr (r.problems.map .str)), ("frames", .num r.frames.length), ("metadata", .num r.metadata.length), ("points", .arr points)]

end Av1

namespace Vp8

open Codecs.Vp8

def nameOf : Error → String
  | .refused code => s!"refused.{code}"
  | .stopped why => s!"stopped.{(repr why).pretty}"
  | .noKeyFrame => "noKeyFrame"

/-- Decode frames, up to the first one that does not end well. -/
def all : List ByteArray → State → (frames : List ByteArray) → String × List ByteArray
  | [], _, frames => ("done", frames)
  | piece :: rest, s, frames =>
    let d := decode piece s
    let ended := d.ended
    let (s, own) := d.output
    let frames := own.elim frames fun frame => frame.bytes :: frames
    if ended = .done then all rest s frames else (ending nameOf ended, frames)

/-- The answer has a sum for each frame, too. -/
def answer (pieces : List ByteArray) : Json :=
  let (ended, frames) := all pieces start []
  let frames := frames.reverse
  .obj [("ended", .str ended), ("frames", .num frames.length), ("md5", .str (sum (frames.foldl (· ++ ·) .empty))), ("each", .arr (frames.map (.str ∘ sum)))]

end Vp8

namespace Vp9

open Codecs.Vp9

def nameOf : Error → String
  | .refused f => s!"refused.{f}"
  | .undefined f => s!"undefined.{f}"

/-- Decode chunks, up to the first one that does not end well. -/
def all : List ByteArray → State → (frames : List ByteArray) → String × List ByteArray
  | [], _, frames => ("done", frames)
  | piece :: rest, s, frames =>
    let d := decode piece s
    let ended := d.ended
    let (s, own) := d.output
    let frames := own.foldl (fun all frame => frame.bytes :: all) frames
    if ended = .done then all rest s frames else (ending nameOf ended, frames)

/-- The answer has a sum for each frame, too. -/
def answer (pieces : List ByteArray) : Json :=
  let (ended, frames) := all pieces start []
  let frames := frames.reverse
  .obj [("ended", .str ended), ("frames", .num frames.length), ("md5", .str (sum (frames.foldl (· ++ ·) .empty))), ("each", .arr (frames.map (.str ∘ sum)))]

end Vp9

namespace H264

open Codecs.H264

def nameOf : Error → String
  | .refused f => s!"refused.{f}"
  | .undefined f => s!"undefined.{f}"

/-- The NAL units of a request: those of `"stream"`, a byte stream, or the ones that `"units"` has one by one, as a file has them that says the length of each. -/
def unitsOf (request : Json) : Except String (List ByteArray) := do
  if (request.field? "units").isNone then return units (← request.get "stream" Json.hex?)
  request.get "units" fun
    | .arr all => all.mapM Json.hex?
    | _ => none

/-- The pictures of some NAL units: how many there are and MD5 of all their samples, or why there are none. A stream that is outside of what the text allows has none. With a seed they have the
grain that their messages describe, of random numbers that follow from it. -/
def answer (all : List ByteArray) (seed : Option Nat := none) : Except String Json := do
  let l ← decoderLinked
  let (frames, ended) := match seed with
    | none => decodeUnits l all
    | some seed => decodeWithGrain l all fun number => FilmGrain.noiseOf (seed + 3 * number)
  if ended != .done || frames.isEmpty then return .obj [("error", .str (if ended = .done then "no picture" else ending nameOf ended)), ("frames", .num frames.length)]
  return .obj [("frames", .num frames.length), ("md5", .str (sum (frames.foldl (fun out frame => out ++ frame.bytes) .empty)))]

/-- The pictures of a byte stream by their sizes in bytes and their SHA-256, `"bytes"` and `"each"`, and how it ended. None of them is kept, so a long stream needs no more memory than a
short one. -/
def each (stream : ByteArray) : Except String Json := do
  let (all, ended) := foldFrames (← decoderLinked) stream (start := []) fun all frame =>
    let bytes := frame.bytes
    (bytes.size, sum bytes .sha256) :: all
  if let .unsupported what := ended then return unsupported s!"H.264, {what}"
  let all := all.reverse
  return .obj [("ended", .str (ending nameOf ended)), ("bytes", .arr (all.map (.num ·.1))), ("each", .arr (all.map (.str ·.2)))]

end H264

/-- The answer to `{"pictures": "h264", "stream": "<hexadecimal digits>"}`, or with `"units": ["<hexadecimal digits>", …]` in the place of the stream. -/
def ofPictures (name : String) (request : Json) : Except String Json := do
  let seed ← match request.field? "grain" with
    | none => pure none
    | some _ => some <$> request.get "grain" Json.nat?
  if name == "h264" then H264.answer (← H264.unitsOf request) seed else return unsupported name

/-- The answer to `{"held": "h264", …}`, with a stream or its units as for pictures: whether it keeps to everything that its text asks of it, and what its own profile and level have
(§A), or the place of the first thing that it does not. `"without"` has places that are not asked, and with `"all"` it is every place that the stream does not keep to. The stream can also be what a
file has (`"of"`, as for `ofFile`). With `"counted"` in the place of `"all"` the numbers that limits are about come, too (`H264.countedBy`). -/
def ofHeld (name : String) (request : Json) (file : Option ByteArray := none) : Except String Json := do
  if name != "h264" then return unsupported name
  let (all, stream) ← match file with
    | some own => pure (Codecs.H264.units own, some own)
    | none => pure (← H264.unitsOf request, ← if (request.field? "units").isSome then pure none else some <$> request.get "stream" Json.hex?)
  if (request.field? "counted").isSome then
    let (places, l, left, ended) ← Codecs.H264.brokenWith H264.counting all stream
    return .obj [("broken", .arr (places.map .str)), ("counted", .obj ((H264.countedBy l left).map fun (name, n) => (name, .num n))), ("ended", .str (ending H264.nameOf ended))]
  if (request.field? "all").isSome then
    let (places, ended) ← Codecs.H264.brokenBy all stream
    return .obj [("broken", .arr (places.map .str)), ("ended", .str (ending H264.nameOf ended))]
  let without := ((request.field? "without").bind (·.arr?)).elim [] fun all => all.filterMap (·.str?)
  let (count, ended) := Codecs.H264.held (← Codecs.H264.checkedLinked) all stream without.contains
  return .obj [if ended = .done && count > 0 then ("kept", .bool true) else ("error", .str (if ended = .done then "no picture" else ending H264.nameOf ended))]

/-- What the samples behind the last sequence of some headers mean (H.264 §E.2.1): their depths, and the numbers that say how they came of light, whether they are written there or inferred. -/
def meaningOf (stream : ByteArray) : Except String Codecs.H264.Color.Meaning := do
  let names := ["BitDepth_Y", "BitDepth_C", "video_full_range_flag", "colour_primaries", "transfer_characteristics", "matrix_coefficients"]
  match ← Codecs.H264.valuesOf stream names with
  | [some luma, some chroma, some full, some primaries, some transfer, some matrix] =>
    return { lumaDepth := luma.toNat, chromaDepth := chroma.toNat, isFull := full = 1, primaries := primaries.toNat, transfer := Codecs.H264.knownTransfer transfer.toNat, matrix := matrix.toNat }
  | _ => throw "no sequence"

/-- The answer to `{"color": "h264", "stream": "<hexadecimal digits>", "light": [<red>, <green>, <blue>]}`, light in parts of 1,000 of full light: the samples of luma and chroma for it. With `"samples"`
in the place of `"light"` it is the light that three samples stand for, in parts of 10,000. -/
def ofColor (name : String) (request : Json) : Except String Json := do
  if name != "h264" then return unsupported name
  let meaning ← match meaningOf (← request.get "stream" Json.hex?) with
    | .error why => return .obj [("error", .str why)]
    | .ok own => pure own
  let three (own : Option Json) : Option (Int × Int × Int) := match own.bind (·.arr?) with
    | some [.num a, .num b, .num c] => some (a, b, c)
    | _ => none
  let none_ := Json.obj [("error", .str "no meaning")]
  match three (request.field? "light"), three (request.field? "samples") with
  | some (r, g, b), _ => return match meaning.samples? ((r : Rat) / 1000, (g : Rat) / 1000, (b : Rat) / 1000) with
    | some (y, cb, cr) => .obj [("samples", .arr [.num y, .num cb, .num cr])]
    | none => none_
  | none, some (y, cb, cr) =>
    let part (x : Raster.Real.Interval) : Json := .num (Raster.roundAway ((x.low.toRat + x.high.toRat) / 2 * 10000))
    return match meaning.color? y cb cr with
      | some (r, g, b) => .obj [("light", .arr [part r, part g, part b])]
      | none => none_
  | none, none => throw "neither light nor samples"

/-- The answer to `{"codec": …, "pieces": […], …}`. -/
def ofCodec (name : String) (request : Json) : Except String Json := do
  let pieces ← request.get "pieces" fun
    | .arr all => all.mapM Json.hex?
    | _ => none
  match name with
  | "av1" =>
    let (ended, frames, samples) ← Av1.answer request pieces
    return .obj [("ended", .str ended), ("frames", .num frames), ("md5", .str (sum samples))]
  | "av1-check" =>
    let framing := if (← request.getD "framing" Json.str? "plain") == "delimited" then Codecs.Av1.Framing.delimited else .plain
    return Av1.checked (pieces.foldl (· ++ ·) .empty) framing
  | "vp8" => return Vp8.answer pieces
  | "vp9" => return Vp9.answer pieces
  | _ => return unsupported name

/-- The answer to `{"codec": …, "of": <path>}`, with what is in this file: its digits in a request would take many times its room. -/
def ofFile (name : String) (stream : ByteArray) : Except String Json :=
  if name == "h264" then H264.each stream else return unsupported name

end Codecs.Run
