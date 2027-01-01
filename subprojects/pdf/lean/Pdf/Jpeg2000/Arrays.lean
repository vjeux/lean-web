import Pdf.Jpeg2000.Decode
import Pdf.Jpeg2000.Extension

/-!
# Components from components, and curves over samples (ITU-T T.801, annexes J and K)

The last steps of a decoder that T.801's baseline asks for (M.9.2.3). What the wavelet transform gives are components of the stream. Stage by stage arrays make others of them
(J.2), the last of which are those of the image, and a curve can go over the samples of each (K.1.1).
-/

namespace Pdf.Jpeg2000

/-! ## Arrays (J.2, J.3.1.1.1) -/

/-- A component between two stages: its samples in a tile, the part of its grid that they are, and how far apart they stand on the reference grid. -/
structure Layer where
  area : Area
  dx : Nat
  dy : Nat
  samples : Samples := .whole #[]
deriving Inhabited

def Samples.at_ (samples : Samples) (i : Nat) : Float :=
  match samples with
  | .whole values => Float.ofInt (values[i]?.getD 0)
  | .real values => Store.get values i

/-- One component out of several, by a row of factors and an offset (J.3.1.1.1, equation J-2), sample by sample. Without factors it is the one of that number. -/
def combined (factors offsets : Option FloatArray) (inputs : Array Samples) (row size : Nat) : FloatArray :=
  let offset := (offsets.map fun own => Store.get own row).getD 0
  size.fold (init := FloatArray.emptyWithCapacity size) fun i _ out =>
    let sum := match factors with
      | some factors => inputs.size.fold (init := 0.0) fun j h sum => sum + Store.get factors (row * inputs.size + j) * inputs[j].at_ i
      | none => (inputs[row]?.map (·.at_ i)).getD 0
    out.push (sum + offset)

/-- One collection of a stage: its components out of those of the stage before (J.2.3). One that no stage has made has only 0s (J.2.3.1). All that go in have samples at the
same places (J.2.3). -/
def Collection.apply (own : Collection) (before after : Array (Option Layer)) : Except Stop (Array (Option Layer)) := do
  let given := own.inputs.map fun i => before[i]?.getD none
  let some first := given.findSome? id | return after
  let place (own : Layer) : Area × Nat × Nat := (own.area, own.dx, own.dy)
  if given.any fun other => other.any fun other => place other ≠ place first then throw (.wrong ⟨0, .jpeg2000 (ofT801 "J.2.3")⟩)
  let size := first.area.width * first.area.height
  let inputs : Array Samples := (given.map fun other => (other.map (·.samples)).getD (.real ⟨.replicate size 0⟩)).toArray
  return own.outputs.zipIdx.foldl (init := after) fun after (to, row) =>
    -- What nothing changes stays as it is, a whole number, too.
    let samples := match own.factors, own.offsets with
      | none, none => inputs[row]?.getD (.real ⟨.replicate size 0⟩)
      | factors, offsets => .real (combined factors offsets inputs row size)
    after.setIfInBounds to (some { first with samples })

/-- A stage: from its components, those of the next one, of which there are `count` (J.2.2). Each that is there goes into a collection (J.2.3.1), and none comes out whose
number is as large as their count (J.2.3.3). -/
def applyStage (stage : List Collection) (count : Nat) (before : Array (Option Layer)) : Except Stop (Array (Option Layer)) := do
  let refuseIf (isWrong : Bool) (part : String) : Except Stop Unit := if isWrong then throw (.wrong ⟨0, .jpeg2000 (ofT801 part)⟩) else pure ()
  let touched := stage.flatMap (·.inputs)
  refuseIf (touched.any (before.size ≤ ·)) "J.2.2"
  refuseIf ((List.range before.size).any fun i => !touched.contains i) "J.2.3.1"
  refuseIf (stage.any fun own => own.outputs.any (count ≤ ·)) "J.2.3.3"
  stage.foldlM (init := .replicate count none) fun after own => own.apply before after

/-- All stages behind each other. How many components go into one is one more than the largest number that it names (J-1), and out of the last one come as many as CBD has
(J.2.2). One that even this one doesn't make has only 0s, too. -/
def applyStages : (stages : List (List Collection)) → (count : Nat) → Array (Option Layer) → Except Stop (Array (Option Layer))
  | [], count, all => if all.size = count then .ok all else .error (.wrong ⟨0, .jpeg2000 (ofT801 "J.2.2")⟩)
  | stage :: rest, count, all => do
    let next := match rest with
      | next :: _ => (next.flatMap (·.inputs)).foldl max 0 + 1
      | [] => count
    applyStages rest count (← applyStage stage next all)

/-! ## Curves (K.2) -/

/-- The nearest whole number of a fraction, and the even one of two that are as near. -/
def nearestOf (x : Rat) : Int :=
  let below := x.floor
  let rest := x - below
  if rest < 1 / 2 then below else if 1 / 2 < rest then below + 1 else below + below % 2

/-- The largest value of so many bits, with a sign or without, by which a value becomes a part of 1 (K.2.1.1). Equation K-3 has for both the number of values without a sign,
which goes against that (`docs/spec-issues/jpeg2000-extension-slips.md`). -/
def largestOf (bits : Nat) (isSigned : Bool) : Nat := 2 ^ (if isSigned then bits - 1 else bits) - 1

/-- A line near 0 and a power behind it, on a part of the largest value, and below 0 the same turned round (K-2). -/
def throughPower (exponent slope threshold a b : Rat) (y : Float) : Float :=
  let of (x : Rat) : Float := Float.ofInt x.num / x.den.toFloat
  let bent (y : Float) : Float := ((y + of b) / of a).pow (1 / of exponent)
  if y < -of threshold then -bent y.abs else if y ≤ of threshold then y / of slope else bent y

/-- A table on a part of the whole range, which goes from 0 to 1 whether the values have a sign or not: between two places on the line between their values (K-6, K-8). -/
def throughTable (least most bits : Nat) (values : Array Nat) (y : Rat) : Rat :=
  let (low, high) : Rat × Rat := (least / (2 ^ 32 - 1 : Nat), most / (2 ^ 32 - 1 : Nat))
  let y := max low (min high y)
  let last := values.size - 1
  let step := (high - low) / last
  let k := min ((y - low) / step).floor.toNat (last - 1)
  let of (k : Nat) : Rat := (values[k]?.getD 0 : Nat) / (2 ^ bits - 1 : Nat)
  of k + (y - (low + k * step)) / step * (of (k + 1) - of k)

/-- Keep a value in the range of so many bits. -/
def inRange (bits : Nat) (isSigned : Bool) (value : Int) : Int :=
  let half : Int := 2 ^ (bits - 1)
  if isSigned then max (-half) (min (half - 1) value) else max 0 (min (2 * half - 1) value)

/-- A value of the image by the curve of its component, from one of so many bits with a sign or without (K-2 to K-9, K.2.3). Where one doesn't change the number of bits, those
of what goes in count. -/
def Bent.at_ (own : Bent) (bits : Nat) (isSigned : Bool) (value : Int) : Int :=
  match own.curve with
  | .none => value
  | .power e s t a b =>
    let y := Float.ofInt value / (largestOf bits isSigned).toFloat
    inRange own.bits own.isSigned (nearest (throughPower e s t a b y * (largestOf own.bits own.isSigned).toFloat))
  | .table least most wide values =>
    let half (bits : Nat) (isSigned : Bool) : Int := if isSigned then 2 ^ (bits - 1) else 0
    let y : Rat := (value + half bits isSigned : Int) / (2 ^ bits - 1 : Nat)
    inRange own.bits own.isSigned (nearestOf (throughTable least most wide values y * (2 ^ own.bits - 1 : Nat)) - half own.bits own.isSigned)
  -- A value below 0 is a sign and how large it is without that, where the greatest one below 0 was the one with all bits (K.2.3).
  | .signAndMagnitude => if 0 ≤ value then value else min (-(2 : Int) ^ (bits - 1) - value - 1) (-1)

/-- Whether a curve changes the bits of its component, as all but two of them can (K.1.3, K.2.3). -/
def Curve.changesBits : Curve → Bool
  | .none | .signAndMagnitude => false
  | _ => true

/-- A function on many whole numbers, of which there are only `count` from `least` on: with more samples than that it is asked for each of them once. -/
def mapEach (least : Int) (count : Nat) (f : Int → Int) (values : Array Int) : Array Int :=
  if values.size ≤ count then values.map f
  else
    let table := Array.ofFn (n := count) fun i => f (least + i.val)
    values.map fun value => if least ≤ value then (table[(value - least).toNat]?).getD (f value) else f value

/-- spec 070 FR7: the table gives for each sample what the function does. -/
theorem mapEach_eq (least : Int) (count : Nat) (f : Int → Int) (values : Array Int) : mapEach least count f values = values.map f := by
  unfold mapEach
  split
  · rfl
  · refine congrArg (Array.map · values) (funext fun value => ?_)
    split
    · rename_i h
      by_cases inside : (value - least).toNat < count
      · simp only [inside, Array.size_ofFn, getElem?_pos, Array.getElem_ofFn, Option.getD_some, Int.toNat_of_nonneg (Int.sub_nonneg.mpr h)]
        exact congrArg f (by omega)
      · simp [inside]
    · rfl

/-- The samples of a component through its curve, and what the component is then. -/
def bentBy (curve : Option Bent) (component : Component) (values : Array Int) : Component × Array Int :=
  match curve with
  | none => (component, values)
  | some own =>
    let { bits, isSigned, .. } := component
    let least : Int := if isSigned then -2 ^ (bits - 1) else 0
    (if own.curve.changesBits then { component with bits := own.bits, isSigned := own.isSigned } else component,
      mapEach least (2 ^ bits) (own.at_ bits isSigned) values)

/-! ## The samples of the image -/

/-- The samples of a component as whole numbers that so many bits can have, without the offset of T.800, which is not for what comes out of arrays (annex J). -/
def unmoved (component : Component) (samples : Samples) : Array Int :=
  match samples with
  | .whole values => values.map (inRange component.bits component.isSigned)
  | .real values => values.size.fold (init := Array.emptyWithCapacity values.size) fun i _ all =>
    all.push (inRange component.bits component.isSigned (nearest (Store.get values i)))

end Pdf.Jpeg2000
