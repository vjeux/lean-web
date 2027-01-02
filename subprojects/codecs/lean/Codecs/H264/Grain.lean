import Codecs.Frame
import Codecs.H264.Messages
import Raster.Real.Elementary

/-!
# The grain of a film

An encoder can take the grain of a film out of its pictures and say in a message how it was, so that whoever shows them puts a similar one in again (§D.2.21). The text says how grain is made of
random numbers, and not which these are: so they are an argument here, `noise`, and the same numbers give the same grain. The text asks for it with a "should", and no decoder here does it unless
it is asked. What a browser puts in is that of a fixed program, which has its random numbers in a table.

Random numbers and cosines are real numbers. Here they are fractions with 32 binary digits behind the point, and what is made of them is worked out without any further rounding.
-/

namespace Codecs.H264.FilmGrain

open Raster

/-- How many digits behind the point a real number has here. -/
def digits : Nat := 32

/-- A real number that is known by two bounds, as the fraction with so many digits that its lower bound has. -/
def fraction (own : Real.Interval) : Rat := ((own.low * Real.twoTo digits).toRat.floor : Rat) / (2 ^ digits : Nat)

/-- π, and the functions of §5.7 that the synthesis names. An argument that has no value gives 0. -/
def pi : Dyadic := ((Real.pi 64).interval 64).low
/-- [H.264: 5.7/15] -/
def cos (x : Dyadic) : Rat := ((Real.sinCos 64 x).map fun own => fraction own.2).getD 0
/-- [H.264: 5.7/34/1, 2] -/
def sqrt (x : Dyadic) : Rat := ((Real.sqrt 64 x).map fraction).getD 0
/-- [H.264: 5.7/21/1, 2] -/
def ln (x : Dyadic) : Rat := ((Real.ln 64 x).map fraction).getD 0

/-- `Round( x )`: to the nearest whole number, a half away from zero (5-18). [H.264: 5.7/17, 29] -/
def round (x : Rat) : Int := if x < 0 then -(-x + 1 / 2).floor else (x + 1 / 2).floor

/-- `Clip3( x, y, z )`. -/
def clip (least most x : Int) : Int := max least (min most x)

/-- One random number with the normal distribution, from two that are spread evenly between 0 and 1 (D-22). [H.264: D.2.21/96] -/
def normal (u v : Dyadic) : Rat := sqrt (.ofIntWithPrec ((-2 * ln u) * (2 ^ digits : Nat)).floor digits) * cos (2 * pi * v)

/-- The matrix of the transform: `r[ i ][ j ]` (D-25). [H.264: D.2.21/103/1, 2] -/
def matrix : Array (Array Rat) := (Array.range 16).map fun i => (Array.range 16).map fun j =>
  (if i = 0 then 1 else sqrt 2) / 4 * cos ((i * (2 * j + 1) : Nat) * pi * (.ofIntWithPrec 1 5))

/-- The inverse cosine transform of a block of 16x16 numbers (D-24): `r^T * z * r`. The text has the two matrices the other way around, which is the transform that goes forward with the `r` of
(D-25), and calls it the inverse one (docs/spec-issues/h264-grain-transform.md). [H.264: D.2.21/100 to 102] -/
def transform (z : Array (Array Rat)) : Array (Array Rat) :=
  let sum (f : Nat → Rat) : Rat := (List.range 16).foldl (fun all k => all + f k) 0
  let at_ (a : Array (Array Rat)) (i j : Nat) : Rat := (a.getD i #[]).getD j 0
  let half := (Array.range 16).map fun i => (Array.range 16).map fun j => sum fun k => at_ matrix k i * at_ z k j
  (Array.range 16).map fun i => (Array.range 16).map fun j => sum fun k => at_ half i k * at_ matrix k j

/-- The values of an interval with those that the text infers where the message has fewer (§D.2.21, units 115 to 149): of a model with frequencies the cuts at 8, the second one as the first, and
0 from below; and of the other model no dependence but the noise itself, in grain that is as high as it is wide. [H.264: D.2.21/115 to 117, 119 to 121, 123 to 125, 127 to 129, 131 to 133,
135, 137 to 139, 141, 143 to 146, 148, 149] -/
def values (model : Nat) (own : List Int) : Nat → Int
  | 0 => own.getD 0 0
  | 1 => own.getD 1 (if model = 0 then 8 else 0)
  | 2 => own.getD 2 (if model = 0 then own.getD 1 8 else 0)
  | 3 => own.getD 3 0
  | 4 => own.getD 4 model
  | n => own.getD n 0

/-- A block of noise without the frequencies that the grain does not have (D-23): those below both lower cuts, and those above one of the upper ones. [H.264: D.2.21/99] -/
def filtered (values : Nat → Int) (noise : Nat → Nat → Rat) : Array (Array Rat) :=
  transform ((Array.range 16).map fun x : Nat => (Array.range 16).map fun y : Nat =>
    let isOut := (x : Int) < values 3 && (y : Int) < values 4 || (x : Int) > values 1 || (y : Int) > values 2
    if isOut then 0 else noise x y)

/-- The parts of the scale of a component that a value of 8 bits is in (D-19, D-20), by their numbers. [H.264: D.2.21/69 to 71, 73, 74, 79] -/
def applicable (all : List GrainInterval) (value : Nat) : List Nat := (all.zipIdx.filter fun (own, _) => own.lowest ≤ value && value ≤ own.highest).map (·.2)

/-- The mean of the 8x8 samples around one, as a value of 8 bits (D-18). Behind the edges of a plane there is its last line, which the text does not say. [H.264: D.2.21/75, 77] -/
def mean (plane : Plane) (depth x y : Nat) : Nat :=
  let (left, top) := (x / 8 * 8, y / 8 * 8)
  let sum := (List.range 64).foldl (init := 0) fun sum k => sum + (plane.sample (min (left + k % 8) (plane.width - 1)) (min (top + k / 8) (plane.height - 1))).toNat
  (clip 0 255 ((sum + 2 ^ (depth - 3)) >>> (depth - 2))).toNat

/-- A sample as a value of 8 bits (D-20). [H.264: D.2.21/80; D.2.21/81/1, 2] -/
def narrow (depth value : Nat) : Nat := if depth = 8 then value else (clip 0 255 ((value + 2 ^ (depth - 9)) >>> (depth - 8))).toNat

/-- A number shifted to the right, as the text writes it: rounded down. -/
def shifted (x : Rat) (by_ : Nat) : Int := (x / (2 ^ by_ : Nat)).floor

/-- The grain of a plane whose samples have the depth of the message. `before` is that of the component before it, none for luma; `noise` has the random numbers of this one, by the number of a
block and the place in it for the first model, and by the place in the plane for the other. Where several parts of the scale hold a sample, the grain of each is added (§D.2.21, units 82 to 84).
[H.264: D.2.21/14, 62, 82, 84, 85, 92 to 94, 105, 109 to 114] -/
def component (grain : Grain) (all : List GrainInterval) (depth : Nat) (plane : Plane) (before : Option (Array (Array Int))) (noise : Nat → Nat → Rat) : Array (Array Int) :=
  let own (i : Nat) : Nat → Int := values grain.model ((all[i]?.map (·.values)).getD [])
  let at_ (a : Array (Array Int)) (x y : Int) : Int := if x < 0 || y < 0 then 0 else (a.getD y.toNat #[]).getD x.toNat 0
  let earlier (x y : Nat) : Int := (before.map fun a => at_ a x y).getD 0
  if grain.model = 0 then
    -- Blocks of 16x16, each filtered by the values of an interval when a sample of it needs them.
    let across := (plane.width + 15) / 16
    let blocks := (List.range ((plane.height + 15) / 16 * across)).toArray.map fun b => (List.range all.length).toArray.map fun i =>
      (Thunk.mk fun _ => filtered (own i) fun x y => noise b (16 * y + x) : Thunk (Array (Array Rat)))
    (Array.range plane.height).map fun y => (Array.range plane.width).map fun x =>
      (applicable all (mean plane depth x y)).foldl (init := 0) fun sum i =>
        let q := (((blocks.getD (y / 16 * across + x / 16) #[])[i]?.map fun b => (b.get.getD (x % 16) #[]).getD (y % 16) 0).getD 0)
        sum + shifted (own i 0 * q + own i 5 * earlier x y) grain.scale
  else
    -- Each sample from those to the left of it and above it that are made before it.
    (Array.range plane.height).foldl (init := #[]) fun done (y : Nat) =>
      done.push <| (Array.range plane.width).foldl (init := #[]) fun row (x : Nat) =>
        let g (dx dy : Int) : Int := if dy = 0 then at_ #[row] (x + dx) 0 else at_ done (x + dx) (y + dy)
        row.push <| (applicable all (narrow depth (plane.sample x y).toNat)).foldl (init := 0) fun sum i =>
          let v := own i
          let (near, slant) := (g (-1) 0 + (v 4 * g 0 (-1)) >>> grain.scale, (v 4 * (g (-1) (-1) + g 1 (-1))) >>> grain.scale)
          let far := g (-2) 0 + (v 4 * v 4 * g 0 (-2)) >>> (2 * grain.scale)
          sum + shifted ((v 0 : Rat) * noise y x + (v 1 * near + v 3 * slant + v 5 * far + v 2 * earlier x y : Int)) grain.scale

/-- A sample with its grain: added to it (D-16), or in proportion to it (D-17). [H.264: D.2.21/55, 57 to 60] -/
def blended (grain : Grain) (depth : Nat) (value : Nat) (own : Int) : Nat :=
  let most : Nat := 2 ^ depth - 1
  (clip 0 most (if grain.blending = 0 then value + own else value + round ((value * own : Int) / (most : Nat)))).toNat

/-- A frame whose depth is that of the message, with its grain: Cb goes by luma, and Cr by Cb (§D.2.21, unit 10). A component that the message does not model stays as it is, and has no grain for
the next one. None for chroma that has fewer samples than luma, or another depth than the message, for how that is brought there and back is not said (unit 11), and for models and ways of
blending that are reserved (units 17 and 54). [H.264: D.2.21/10, 11, 61] -/
def synthesize (grain : Grain) (noise : (component : Nat) → Nat → Nat → Rat) (frame : Frame) : Option Frame :=
  let hasChroma := frame.planes.size > 1 && (grain.components.drop 1).any (!·.isEmpty)
  if grain.model > 1 || grain.blending > 1 || frame.bitDepth != grain.lumaDepth || hasChroma && (frame.subX != 0 || frame.subY != 0 || frame.chromaDepth?.getD frame.bitDepth != grain.chromaDepth) then none else
    let (planes, _) := frame.planes.toList.zipIdx.foldl (init := (#[], (none : Option (Array (Array Int))))) fun (out, before) (plane, c) => match grain.components[c]? with
      | none | some [] => (out.push plane, none)
      | some all =>
        let depth := if c = 0 then frame.bitDepth else frame.chromaDepth?.getD frame.bitDepth
        let own := component grain all depth plane before (noise c)
        let samples := (Array.range (plane.width * plane.height)).map fun k =>
          (blended grain depth (plane.samples.getD k 0).toNat ((own.getD (k / plane.width) #[]).getD (k % plane.width) 0)).toUInt16
        (out.push { plane with samples }, some own)
    some { frame with planes }

/-- The random numbers of a seed, for who has none of its own: two numbers from 1 to 2²⁴ - 1 for each place, by a generator whose next state is 69069 times the last one and 1 more, made into one
with the normal distribution. The text leaves it open which these are. -/
def noiseOf (seed : Nat) (component block place : Nat) : Rat :=
  let mix (n : Nat) : Nat := let n := (n * 69069 + 1) % 2 ^ 32; (n ^^^ n >>> 15) * 2654435761 % 2 ^ 32
  let first := mix (mix (mix (seed + component) + block) + place)
  let part (n : Nat) : Dyadic := .ofIntWithPrec (n % (2 ^ 24 - 1) + 1 : Nat) 24
  normal (part first) (part (mix first))

/-! ## For which pictures a message holds -/

/-- What a message about grain leaves for the pictures that are shown behind its own one: it takes back what was said before (§D.2.21, units 13 and 155), and holds for its own picture alone when its
period is 0, or else until another one is said or the next sequence begins (units 152 to 158). `begins` says whether that is so here. [H.264: D.2.21/150, 152 to 158] -/
def persisting (now : Option Grain) (begins : Bool) (messages : List Message) : Option Grain × Option Grain :=
  let said := messages.findSome? fun | .grain own => some own | _ => none
  match said with
  | some own => (own, own.filter (·.period > 0))
  | none => let now := if begins then none else now; (now, now)

end Codecs.H264.FilmGrain
