import Codecs.Decoded
import Codecs.Frame
import Codecs.Gen.Vp9.Facts
import Codecs.Gen.Vp9.Program
import Codecs.Notation.Lenient

/-!
# VP9, decoded

`codecs-notation` makes a program of VP9's specification: its syntax tables, its pseudo-code and its sentences (spec 068 FR7, FR21). Here that program is run on
the chunks that a container has. What is by hand is where the bytes come from, how a chunk is cut into frames, and a limit on the size of a frame.
-/

namespace Codecs.Vp9

open Notation

/-- VP9 with what this library asks of it besides: a frame has no more samples than `Most_Samples` (FR16). -/
def extended : Program :=
  let samples : Expr := .between .times (.name "FrameWidth") (.name "FrameHeight")
  program
    |>.with "Most_Samples" (2 ^ 28)
    |>.also "compute_image_size" (after := [.step (.call "limit" [samples, .name "Most_Samples"])])

/-- VP9 with its names resolved. That none is missing is seen when it is built (suite `codecs/notation`). -/
def linked : Except String Linked := extended.link.map (·.lenient)

structure Limits where
  /-- The most samples that the luma of a frame may have. The largest picture of level 6.2 has 35,651,584 (§A.1). -/
  samples : Nat := 2 ^ 28
deriving Repr, Inhabited

/-- Why a stream is not decoded to its end: the function of the text, or its process, where it stops. -/
inductive Error where
  /-- What conforming streams keep to does not hold. -/
  | refused (function : String)
  /-- The stream needs something that nothing has set: the text gives it no meaning. -/
  | undefined (function : String)
deriving Repr, DecidableEq, Inhabited

/-- What a decoder keeps from one chunk to the next. -/
structure State where
  own : Notation.State
deriving Inhabited

/-- A decoder that has seen nothing. -/
def start (limits : Limits := {}) : State :=
  match linked with
  | .ok l => { own := (l.set "Most_Samples" limits.samples l.start).getD l.start }
  | .error _ => default

/-- A chroma sample at the place of a luma sample, by the types of ITU-T H.273. The text takes it to be there when nothing outside of the stream says another place (§7.2.2, its third note). -/
def colocated : Nat := 2

/-- What `color_space` and `color_range` say (§7.2.2), by the numbers of ITU-T H.273. BT.601 has two sets of primaries, and the text does not say which: it is read
as the one for 525 lines. [VP9: 7.2.2/note-3/1, 2] -/
def signals (space range : Int) : Signals :=
  let (primaries, transfer, matrix) : Nat × Nat × Nat := match space with
    | 1 | 3 => (6, 6, 6)
    | 2 => (1, 1, 1)
    | 4 => (7, 7, 7)
    | 5 => (9, 1, 9)
    | 7 => (1, 13, 0)
    | _ => (2, 2, 2)
  { primaries, transfer, «matrix» := matrix, isFull := range = 1, chromaPlace := some colocated }

/-- The least and the most value of luma and of chroma when a stream says that its samples do not use all of theirs (§7.2.2). A decoder changes no sample for it. [VP9: 7.2.2/table-2] -/
def studio (bitDepth : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let scale := 1 <<< (bitDepth - 8)
  ((16 * scale, 235 * scale), (16 * scale, 240 * scale))

/-- The size at which the frame that was read last wants to be shown (§7.2.4): a hint for who shows it, and no part of decoding. [VP9: 7.2.4/1/1, 2] -/
def renderSize (l : Linked) (s : Notation.State) : Option (Nat × Nat) := do
  let number (x : String) := (l.number x s).map (·.toNat)
  if (← number "render_and_frame_size_different") = 1 then return ((← number "render_width_minus_1") + 1, (← number "render_height_minus_1") + 1)
  return (← number "FrameWidth", ← number "FrameHeight")

/-- Something that was shown (§8.9): none when a sample of it was never written, or when there is no frame at all in the place that is to be shown again. -/
def shown : List Int × List Arr → Option Frame
  | ([width, height, subX, subY, bitDepth, space, range], [planes]) => do
    if width ≤ 0 || height ≤ 0 then none
    let width := width.toNat
    let height := height.toNat
    let subX := subX.toNat
    let subY := subY.toNat
    let luma ← Plane.ofRows (planes.array 0) width height
    let chroma ← [1, 2].mapM fun i => Plane.ofRows (planes.array i) ((width + subX) >>> subX) ((height + subY) >>> subY)
    return { bitDepth := bitDepth.toNat, subX, subY, planes := (luma :: chroma).toArray, signals := signals space range }
  | _ => none

/-- The frames up to the first one that has something missing, and whether there is one. -/
def frames : List (List Int × List Arr) → List Frame × Bool
  | [] => ([], false)
  | one :: rest => match shown one with
    | none => ([], true)
    | some f =>
      let (all, isMissing) := frames rest
      (f :: all, isMissing)

/-- One frame of so many bytes from here on, with all that is done behind it (§8.1). What it leaves of its bytes is passed over. [VP9: 7.1/2] -/
def one (l : Linked) (size : Nat) (s : Notation.State) : Notation.State :=
  if s.signal != .on then s else
    let first := s.position
    let s := l.call "process_8_1" [] ((l.set "Frame_Size" size s).getD s)
    if s.signal = .on then { s with position := first + 8 * size } else s

/-- How many bytes each frame of a chunk has: those that its index says (§B.2.1), or all of them. [VP9: 7.1/3/1, 2; B.1/1; B.1/2/1, 2; B.3/2; B.4/1] -/
def sizes (l : Linked) (data : ByteArray) (s : Notation.State) : List Nat :=
  let s := l.call "is_superframe" [data.size] s
  let number (x : String) := ((l.number x s).getD 0).toNat
  let count := number "NumFrames"
  let bytes := number "SzBytes"
  if data.size = 0 || !(s.signal == .on) || (l.number "Is_Superframe" s).getD 0 = 0 then [data.size] else
    let first := data.size - 1 - count * bytes
    (List.range count).map fun i => (List.range bytes).foldr (init := 0) fun j size => size * 256 + (if h : first + i * bytes + j < data.size then data[first + i * bytes + j].toNat else 0)

@[noinline] def run (l : Linked) (data : ByteArray) (s : Notation.State) : Notation.State :=
  let s := { s with signal := .on, why := .none, input := data, position := 0, shown := #[] }
  (sizes l data s).foldl (init := s) fun s size => one l size s

/-- Decode a chunk: a frame, or a superframe with several. The state that it gives goes on with the next one. [VP9: 7.1/1; 8.1/1; B.3/1] -/
def decode (data : ByteArray) (s : State) : Decoded (State × List Frame) Error :=
  match linked with
  | .error why => { output := (s, []), used := 0, ended := .unsupported why }
  | .ok l =>
    let own := run l data s.own
    let (all, isMissing) := frames own.shown.toList
    { output := ({ own := { own with input := .empty, shown := #[] } }, all)
      used := own.position / 8
      ended := if isMissing then .error (.undefined "show") else if own.signal = .on then .done else match own.why with
        | .none => .done
        | .input => .needsInput
        | .nothing f _ => .error (.undefined f)
        | .refused f _ => .error (.refused f)
        | .limit name => .limit name
        | .unsupported what => .unsupported what }

end Codecs.Vp9
