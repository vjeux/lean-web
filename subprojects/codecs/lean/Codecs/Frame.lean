import Codecs.Notation.Value

/-!
# A frame

What a video codec shows: up to three planes of samples, luma or green first, and what its stream says about their colors (spec 068 FR14).
-/

namespace Codecs

/-- One plane: `width * height` samples, row by row from the top, each from left to right. -/
structure Plane where
  width : Nat
  height : Nat
  samples : Array UInt16
deriving Inhabited

namespace Plane

/-- The sample `x` across and `y` down, and zero outside of the plane. -/
def sample (p : Plane) (x y : Nat) : UInt16 := if x < p.width then p.samples.getD (y * p.width + x) 0 else 0

/-- A plane of the samples that an array of rows has; none when one of them was never written. -/
def ofRows (rows : Notation.Arr) (width height : Nat) : Option Plane :=
  let (samples, isWhole) := height.fold (init := (Array.emptyWithCapacity (width * height), true)) fun y _ all =>
    let row := rows.array y
    width.fold (init := all) fun x _ (all, isWhole) =>
      let v := row.number x
      (all.push v.toNat.toUInt16, isWhole && v != Notation.nothing)
  if isWhole then some { width, height, samples } else none

/-- Its bytes: one for each sample of up to 8 bits, and two, the lower one first, for more. -/
def bytes (p : Plane) (bitDepth : Nat) (out : ByteArray := .empty) : ByteArray :=
  p.samples.foldl (init := out) fun out (v : UInt16) => if bitDepth > 8 then (out.push v.toUInt8).push (v >>> 8).toUInt8 else out.push v.toUInt8

end Plane

/-- What a stream says about the colors of its frames, by the numbers of ITU-T H.273. -/
structure Signals where
  primaries : Nat
  transfer : Nat
  matrix : Nat
  /-- Whether samples use all their values. -/
  isFull : Bool
  /-- Where chroma samples stand, by the codec's own numbers; none when the stream does not say it. In a picture of two fields it is that of the first line, and of every second one from there on. -/
  chromaPlace : Option Nat := none
  /-- The same for the other lines, where a stream says something else of these: only H.264 and H.265 do. -/
  chromaPlaceBelow : Option Nat := none
deriving Repr, DecidableEq, Inhabited

/-- [VP9: 7.2.2/table-3] -/
structure Frame where
  /-- How many bits a sample has: one of luma, where chroma has another depth. -/
  bitDepth : Nat
  /-- By how many bits the place of a chroma sample is shifted to the right, across and down: 1 and 1 for 4:2:0. -/
  subX : Nat
  subY : Nat
  /-- One plane when there is no color, else three. -/
  planes : Array Plane
  signals : Signals
  /-- The layer in time and the one in space that the frame is of; zero where a stream has none. -/
  temporal : Nat := 0
  spatial : Nat := 0
  /-- How many bits a sample of chroma has, where that is not as many as one of luma has: only H.264 and H.265 have such pictures. -/
  chromaDepth? : Option Nat := none
  /-- How wide a sample of luma is, and how high, in one unit, where the stream says it: a picture with others than squares is shown wider or higher than it has samples. -/
  sampleShape? : Option (Nat × Nat) := none
deriving Inhabited

namespace Frame

def width (f : Frame) : Nat := (f.planes.getD 0 default).width
def height (f : Frame) : Nat := (f.planes.getD 0 default).height

/-- The planes one after the other. Where luma and chroma have two depths all samples have as many bytes as the greater one needs. -/
def bytes (f : Frame) : ByteArray := f.planes.foldl (init := .empty) fun out p => p.bytes (max f.bitDepth (f.chromaDepth?.getD 0)) out

end Frame

end Codecs
