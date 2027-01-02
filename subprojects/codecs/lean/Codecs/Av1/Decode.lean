import Codecs.Decoded
import Codecs.Frame
import Codecs.Gen.Av1.Program
import Codecs.Notation.Lenient

/-!
# AV1, decoded

`codecs-notation` makes a program of AV1's specification: its syntax tables, its pseudo-code and its sentences (spec 068 FR6, FR21). Here that program is run on
bytes. What is by hand is where they come from, which frames of a stream with layers are given, and a limit on the size of a frame.
-/

namespace Codecs.Av1

open Notation

/-- AV1 with what this library asks of it besides. Each is off, or as wide as can be, until `start` sets it.

- A frame has no more samples than `Most_Samples` (FR16).
- `Without_Grain` leaves film grain out.
- `Least_Width` is what superresolution leaves of a frame at least, or all of it; then nothing is scaled up again (`Rules`).
- Where a temporal unit begins, a frame without anything in it is shown. -/
def extended : Program :=
  let samples : Expr := .between .times (.name "UpscaledWidth") (.name "FrameHeight")
  let width : Expr := .call "Max" [.name "FrameWidth", .call "Min" [.name "Least_Width", .name "UpscaledWidth"]]
  program
    |>.with "Most_Samples" (2 ^ 28) |>.with "Without_Grain" 0 |>.with "Least_Width" 0
    |>.also "compute_image_size" (after := [.step (.call "limit" [samples, .name "Most_Samples"])])
    |>.also "process_7_18_3_1" (before := [.branch (.name "Without_Grain") (.give none) .skip])
    |>.also "superres_params" (after := [.assign (.name "FrameWidth") .is width])
    |>.also "process_7_16" (before := [
        .branch (.between .and (.name "Least_Width") (.between .eq (.name "FrameWidth") (.name "UpscaledWidth"))) (.give (some (.name "inputFrame"))) .skip])
    |>.also "temporal_delimiter_obu" (after := [.step (.call "show" [])])

/-- AV1 with its names resolved. That none is missing is seen when it is built (suite `codecs/notation`). -/
def linked : Except String Linked := extended.link.map (·.lenient)

/-- Which frames are given where a stream has layers: the text leaves it to the application (§7.18.1). -/
inductive Layers where
  /-- Every frame that the stream shows. -/
  | all
  /-- One of each temporal unit, of the highest layer in space that it has. -/
  | highest
deriving Repr, DecidableEq, Inhabited

/-- What the text leaves to a decoder. -/
structure Choices where
  /-- Which of the operating points of the stream is decoded, by its number (§6.4.1). -/
  operatingPoint : Nat := 0
  layers : Layers := .highest
  /-- Whether frames are shown with their film grain. The text asks for it; without it a stream can be compared with decoders that add it elsewhere. -/
  grain : Bool := true
deriving Repr, Inhabited

/-- Where decoders do something else than the text (DIFFERENCES.md). -/
structure Rules where
  /-- How wide superresolution leaves a frame at least, if it was so wide before. The text has no such width (§5.9.8), and asks of streams that a frame is
  scaled up when they say so (§7.16), and to keep to 16 (§A.3). -/
  leastWidth : Nat := 0
deriving Repr, Inhabited

/-- libaom (`av1/common/resize.c`) and dav1d (`src/obu.c`): notices in `spec-data/libaom/abc4ebfd` and `spec-data/dav1d/1.6.0`. -/
-- From https://aomedia.googlesource.com/aom/+/abc4ebfd768677eae3d34ba08c47538037ed1d36/av1/common/resize.c#1272
-- From https://github.com/videolan/dav1d/blob/fea5342874fecce9020b0580073962b1e4999b15/src/obu.c#L390-L392
def Rules.libraries : Rules := { leastWidth := 16 }

structure Limits where
  /-- The most samples that the luma of a frame may have. The largest frame of level 6.3 has 35,651,584 (§A.3). -/
  samples : Nat := 2 ^ 28
deriving Repr, Inhabited

/-- How OBUs stand in the bytes. -/
inductive Framing where
  /-- One after the other, each with its size (§5.2). -/
  | plain
  /-- In temporal units and frame units with their lengths (Annex B). -/
  | delimited
deriving Repr, DecidableEq, Inhabited

/-- Why a stream is not decoded to its end: the function of the text, or its process, where it stops. -/
inductive Error where
  /-- What conforming streams keep to does not hold. -/
  | refused (function : String)
  /-- The stream needs something that nothing has set: the text gives it no meaning. -/
  | undefined (function : String)
deriving Repr, DecidableEq, Inhabited

/-- What a decoder keeps from one temporal unit to the next. -/
structure State where
  own : Notation.State
  layers : Layers := .highest
deriving Inhabited

/-- A decoder that has seen nothing. -/
def start (choices : Choices := {}) (rules : Rules := {}) (limits : Limits := {}) : State :=
  match linked with
  | .ok l =>
    let set (x : String) (n : Nat) (s : Notation.State) := (l.set x n s).getD s
    let own := l.start |> set "Operating_Point" choices.operatingPoint |> set "Most_Samples" limits.samples
      |> set "Without_Grain" (if choices.grain then 0 else 1) |> set "Least_Width" rules.leastWidth
    { own, layers := choices.layers }
  | .error _ => default

/-- OBUs one after the other until the bytes end, each a byte at least. -/
def units (l : Linked) : (count : Nat) → Notation.State → Notation.State
  | 0, s => s
  | count + 1, s =>
    let left := s.input.size - s.position / 8
    if left = 0 || s.signal != .on then s else units l count (l.call "open_bitstream_unit" [left] s)

def signals (primaries transfer «matrix» range place : Int) : Signals where
  primaries := primaries.toNat
  transfer := transfer.toNat
  «matrix» := «matrix».toNat
  isFull := range != 0
  chromaPlace := if place = nothing then none else some place.toNat

/-- A frame, and whether its stream has layers (§7.18.1). -/
structure Shown where
  frame : Frame
  isLayered : Bool
deriving Inhabited

/-- Something that was shown (§7.18): nothing where a temporal unit begins, else a frame, or none when a sample of it was never written. -/
def shown : List Int × List Arr → Option (Option Shown)
  | ([width, height, subX, subY, bitDepth, mono, layers, temporal, spatial, primaries, transfer, matrix, range, place], planes) => some do
    let width := width.toNat
    let height := height.toNat
    let subX := subX.toNat
    let subY := subY.toNat
    let planes ← (if mono = 0 then planes else planes.take 1).zipIdx.mapM fun (rows, i) =>
      if i = 0 then Plane.ofRows rows width height else Plane.ofRows rows ((width + subX) >>> subX) ((height + subY) >>> subY)
    return {
      isLayered := layers != 0
      frame := {
        bitDepth := bitDepth.toNat, subX, subY, planes := planes.toArray
        signals := signals primaries transfer matrix range place
        temporal := temporal.toNat
        spatial := spatial.toNat } }
  | _ => none

/-- The frames of each temporal unit, by where they begin, up to the first one that has something missing; and whether there is one. -/
def grouped (all : List (List Int × List Arr)) : List (List Shown) × Bool := match all with
  | [] => ([[]], false)
  | one :: rest => match shown one with
    | some none => ([[]], true)
    | some (some f) => match grouped rest with
      | (own :: all, isMissing) => ((f :: own) :: all, isMissing)
      | ([], isMissing) => ([[f]], isMissing)
    | none =>
      let (all, isMissing) := grouped rest
      ([] :: all, isMissing)

/-- One frame of a temporal unit, of its highest layer: the last of these. A stream without layers leaves no choice, and all of its frames are given. -/
def highestOf (all : List Shown) : List Frame :=
  if all.all (!·.isLayered) then all.map (·.frame) else
    (all.foldl (init := none) fun best f => match best with
      | some (b : Frame) => if f.frame.spatial ≥ b.spatial then some f.frame else best
      | none => some f.frame).toList

def Layers.of (l : Layers) (all : List (List Shown)) : List Frame := match l with
  | .all => all.flatten.map (·.frame)
  | .highest => all.flatMap highestOf

/-- Run the text's own loop over the bytes, by how OBUs stand there. They begin a temporal unit, whether its delimiter is there or not: MP4 and WebM leave it
out. -/
@[noinline] def run (l : Linked) (framing : Framing) (data : ByteArray) (s : Notation.State) : Notation.State :=
  let s := l.call "temporal_delimiter_obu" [] { s with signal := .on, why := .none, input := data, position := 0, shown := #[] }
  match framing with
  | .plain => units l data.size s
  | .delimited => l.call "bitstream" [] s

/-- Decode bytes: whole temporal units. The state that it gives goes on with the next ones.

When it ends with `needsInput` or an error, a frame may have been left in the middle. Whoever has more of the same bytes then gives all of them to the state from
before the call. The state that is left can go on with another temporal unit; what is shown then is right from the next key frame on. -/
def decode (data : ByteArray) (s : State) (framing : Framing := .plain) : Decoded (State × List Frame) Error :=
  match linked with
  | .error why => { output := (s, []), used := 0, ended := .unsupported why }
  | .ok l =>
    let own := run l framing data s.own
    let (groups, isMissing) := grouped own.shown.toList
    { output := ({ s with own := { own with input := .empty, shown := #[] } }, s.layers.of groups)
      used := own.position / 8
      ended := if isMissing then .error (.undefined "show") else if own.signal = .on then .done else match own.why with
        | .none => .done
        | .input => .needsInput
        | .nothing f _ => .error (.undefined f)
        | .refused f _ => .error (.refused f)
        | .limit name => .limit name
        | .unsupported what => .unsupported what }

/-- What a sequence header says about all frames behind it (§5.5). -/
structure Sequence where
  profile : Nat
  /-- The level and the tier of the first operating point, by their numbers (§A.3). -/
  level : Nat
  tier : Nat
  bitDepth : Nat
  isMonochrome : Bool
  subX : Nat
  subY : Nat
  /-- The largest size of a frame. Each says its own. -/
  width : Nat
  height : Nat
  signals : Signals
  /-- `color_description_present_flag`: whether it says its primaries, function and matrix itself. -/
  hasColors : Bool
deriving Repr, DecidableEq, Inhabited

/-- The first sequence header of some OBUs, each with its size: of a stream, or of the box of a container that has them. None when there is none before the first
frame. Nothing is decoded. -/
def sequence? (data : ByteArray) : Option Sequence := do
  let l ← linked.toOption
  let rec find : (count : Nat) → Notation.State → Option Notation.State
    | 0, _ => none
    | count + 1, s =>
      let left := s.input.size - s.position / 8
      if left = 0 then none else
        let s := l.call "open_bitstream_unit" [left] s
        if s.signal != .on then none else if l.number "obu_type" s == some 1 then some s else find count s
  let s ← find data.size { l.start with input := data }
  let number (x : String) := (l.number x s).map (·.toNat)
  let first (x : String) := ((l.array x s).number 0).toNat
  return {
    profile := ← number "seq_profile"
    level := first "seq_level_idx"
    tier := first "seq_tier"
    bitDepth := ← number "BitDepth"
    isMonochrome := (← number "mono_chrome") != 0
    subX := ← number "subsampling_x"
    subY := ← number "subsampling_y"
    width := (← number "max_frame_width_minus_1") + 1
    height := (← number "max_frame_height_minus_1") + 1
    signals := signals (← l.number "color_primaries" s) (← l.number "transfer_characteristics" s) (← l.number "matrix_coefficients" s) (← l.number "color_range" s)
      ((l.number "chroma_sample_position" s).getD nothing)
    hasColors := (← number "color_description_present_flag") != 0 }

end Codecs.Av1
