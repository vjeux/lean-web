import Pdf.Jpeg2000.Order
import Pdf.Jpeg2000.Planes
import Pdf.Jpeg2000.Wavelet

/-!
# From coefficients to samples (ITU-T T.800, annexes E, G and H)

The decoder of a codestream: what the bit-planes give is made as large again as it was, put together by the wavelet transform, and moved back to where
the samples were.
-/

namespace Pdf.Jpeg2000

open Gen (Kind)

/-! ## Steps (E.1) -/

/-- The exponent and the mantissa of a sub-band's step (E.1.1.1): one of its own, or the one of the lowest sub-band (E-5). The sub-bands stand in the
order of F.3.1: `LL`, and then `HL`, `LH` and `HH` of each level. -/
def stepOf (quantization : Quantization) (levels resolution place : Nat) : Option (Nat × Nat) :=
  let i := if resolution = 0 then 0 else 3 * (resolution - 1) + 1 + place
  match quantization.steps with
  | .none exponents => exponents[i]?.map (·, 0)
  | .derived exponent mantissa =>
    -- `nb` is the number of levels for the two lowest resolutions, and then one less for each.
    let nb := if resolution = 0 then levels else levels - resolution + 1
    if levels ≤ exponent + nb then some (exponent + nb - levels, mantissa) else none
  | .expounded steps => steps[i]?

/-- How many bit-planes a sub-band can have, `M_b` (E-2). -/
def planesOf (quantization : Quantization) (exponent : Nat) : Nat := quantization.guardBits + exponent - 1

/-- The size of a step (E-3, E-4), for components of so many bits. -/
def stepSize (bits : Nat) (kind : Kind) (exponent mantissa : Nat) : Float :=
  Float.scaleB (1 + mantissa.toFloat / 2048) ((bits + gainOf kind : Nat) - (exponent : Int))

/-- What a coefficient is without the part that a region has above the rest (H.1): its value and how many of its `planes` lowest bits aren't known,
where `below` of all of its bits aren't. Coefficients of the region stand `shift` bits higher than the others, which are below all of them. -/
def lowered (planes shift value below : Nat) : Nat × Nat :=
  if shift < below then (value >>> shift, below - shift)
  else
    let high := value >>> shift
    if high ≠ 0 then (high, 0) else (value % 2 ^ planes, min planes below)

/-- A coefficient by the reversible path (E-7, E-8). Where bits aren't known, it is taken in the middle of what it can be. -/
def whole (value unknown : Nat) (isNegative : Bool) : Int :=
  if value = 0 then 0
  else
    let own : Int := if unknown = 0 then value else value + 2 ^ (unknown - 1)
    if isNegative then -own else own

/-- A coefficient by the irreversible path (E-6), with the same choice. -/
def real (step : Float) (value unknown : Nat) (isNegative : Bool) : Float :=
  if value = 0 then 0
  else
    let own := (value.toFloat + Float.scaleB 0.5 unknown) * step
    if isNegative then -own else own

/-! ## A component of a tile -/

/-- The coefficients of a resolution level, each where the wavelet transform wants it. `of` makes them, from the kind of the sub-band and its step. -/
@[specialize] def coefficientsOf {S α : Type} [Store S α] (data : ByteArray) (own : TileComponent) (precincts : Array Precinct) (r : Nat)
    (of : (kind : Kind) → (exponent mantissa value unknown : Nat) → Bool → α) : Except Stop (S × Bool) := do
  let level := own.levels[r]?.getD default
  let { coding, quantization, shift } := own.choice
  let mut plane : S := Store.new (level.area.width * level.area.height)
  let mut isWrong := false
  for precinct in precincts do
    if precinct.level = r then
      for (part, i) in (precinct.parts.getD #[]).toList.zipIdx do
        for block in part.blocks do
          if block.passes ≠ 0 then
            let some (exponent, mantissa) := stepOf quantization coding.levels r i | throw (.wrong ⟨0, .jpeg2000 "A.6.4"⟩)
            let planes := planesOf quantization exponent
            -- More bit-planes than there can be, and more than anybody can add up.
            if planes + shift ≤ block.missing then throw (.wrong ⟨0, .jpeg2000 "B.10.5"⟩)
            let decoded := decodeBlock coding.style part.kind data (planes + shift - block.missing) block
            isWrong := isWrong || decoded.scan.isWrong
            let offset := if r = 0 then (0, 0) else offsetOf part.kind
            let step := if r = 0 then 1 else 2
            let area := block.area
            plane := area.height.fold (init := plane) fun y _ plane =>
              let first := (step * (area.y0 + y) + offset.2 - level.area.y0) * level.area.width + (step * area.x0 + offset.1 - level.area.x0)
              area.width.fold (init := plane) fun x _ plane =>
                let (value, below, isNegative) := decoded.at_ x y
                let (value, unknown) := lowered planes shift value below
                Store.set plane (first + step * x) (of part.kind exponent mantissa value unknown isNegative)
  return (plane, isWrong)

/-- The samples of a component in a tile before they are moved: whole numbers, or real ones. -/
inductive Samples where
  | whole (values : Array Int)
  | real (values : FloatArray)

/-- All levels of a component in a tile (F.3.1). -/
def samplesOf (data : ByteArray) (own : TileComponent) (precincts : Array Precinct) : Except Stop (Samples × Bool) := do
  let count := own.levels.size
  if own.choice.coding.isReversible then
    let planes ← (List.range count).mapM fun r => do
      let (plane, isWrong) ← coefficientsOf (S := Array Int) data own precincts r fun _ _ _ => whole
      return (((own.levels[r]?.getD default).area, plane), isWrong)
    return (.whole (reconstructed inverse53 (planes.map (·.1))).2, planes.any (·.2))
  else
    let bits := own.component.bits
    let planes ← (List.range count).mapM fun r => do
      let (plane, isWrong) ← coefficientsOf (S := FloatArray) data own precincts r fun kind exponent mantissa =>
        real (stepSize bits kind exponent mantissa)
      return (((own.levels[r]?.getD default).area, plane), isWrong)
    return (.real (reconstructed inverse97 (planes.map (·.1))).2, planes.any (·.2))

/-! ## The transforms of three components (annex G) -/

/-- The inverse of the reversible one (G-6 to G-8). -/
def unmixWhole (y0 y1 y2 : Array Int) : Array Int × Array Int × Array Int :=
  y0.size.fold (init := (y0, y1, y2)) fun i _ (a, b, c) =>
    let (own, first, second) := (a[i]?.getD 0, b[i]?.getD 0, c[i]?.getD 0)
    let middle := own - (first + second) / 4
    (a.setIfInBounds i (second + middle), b.setIfInBounds i middle, c.setIfInBounds i (first + middle))

/-- The factors of a transform, row by row. -/
def factorsOf (rows : List (Rat × Rat × Rat)) : Array Float :=
  let of (x : Rat) : Float := Float.ofInt x.num / x.den.toFloat
  (rows.flatMap fun (a, b, c) => [of a, of b, of c]).toArray

def inverseFactors : Array Float := factorsOf Gen.inverseComponents
def forwardFactors : Array Float := factorsOf Gen.forwardComponents

/-- The irreversible one or its inverse, by its factors (G-9 to G-14). -/
def mixReal (factors : Array Float) (a b c : FloatArray) : FloatArray × FloatArray × FloatArray :=
  let f (i : Nat) : Float := factors[i]?.getD 0
  a.size.fold (init := (a, b, c)) fun i _ (a, b, c) =>
    let (x, y, z) := (Store.get a i, Store.get b i, Store.get c i)
    let sum (row : Nat) : Float := f (3 * row) * x + f (3 * row + 1) * y + f (3 * row + 2) * z
    (Store.set a i (sum 0), Store.set b i (sum 1), Store.set c i (sum 2))

/-- The nearest whole number, and the even one of two that are as near. -/
def nearest (x : Float) : Int :=
  let below := x.floor
  let own := below.toInt64.toInt
  let rest := x - below
  if rest < 0.5 then own else if 0.5 < rest then own + 1 else own + own % 2

/-- Move a component back and keep it in its range (G.1.2). The text leaves open what a sample outside of that becomes: the nearest one that there is. -/
def finished (component : Component) (samples : Samples) : Array Int :=
  let half : Int := 2 ^ (component.bits - 1)
  let (shift, least, most) := if component.isSigned then (0, -half, half - 1) else (half, 0, 2 * half - 1)
  let own (value : Int) : Int := max least (min most (value + shift))
  match samples with
  | .whole values => values.map own
  | .real values => values.size.fold (init := Array.emptyWithCapacity values.size) fun i _ all => all.push (own (nearest (Store.get values i)))

/-- Whether three components can be transformed together: they have as many samples, at the same places (G.2, G.3). -/
def areTransformable (own : Array TileComponent) : Bool :=
  3 ≤ own.size && (List.range 3).all fun i => (own[i]?.map fun own => (own.area, own.component.dx, own.component.dy)) =
    own[0]?.map fun own => (own.area, own.component.dx, own.component.dy)

/-- The inverse of the transform of the first three components, if a tile has one (G.2, G.3). All three have to be alike. -/
def unmixed (own : Array TileComponent) (samples : Array Samples) : Except Stop (Array Samples) :=
  match areTransformable own, (samples.toList.take 3 : List Samples) with
  | true, [.whole a, .whole b, .whole c] =>
    let (a, b, c) := unmixWhole a b c
    .ok (((samples.setIfInBounds 0 (.whole a)).setIfInBounds 1 (.whole b)).setIfInBounds 2 (.whole c))
  | true, [.real a, .real b, .real c] =>
    let (a, b, c) := mixReal inverseFactors a b c
    .ok (((samples.setIfInBounds 0 (.real a)).setIfInBounds 1 (.real b)).setIfInBounds 2 (.real c))
  | _, _ => .error (.wrong ⟨0, .jpeg2000 "G.2"⟩)

/-! ## The whole image -/

/-- Whether a component has the steps that belong to its filter: exponents alone for the reversible one (table A.29), and steps for the other one (table A.30). -/
def Choice.hasItsSteps (own : Choice) : Bool :=
  own.coding.isReversible = match own.quantization.steps with | .none _ => true | _ => false

/-- A component of an image: its samples row by row. -/
structure Plane where
  component : Component
  width : Nat
  height : Nat
  values : Array Int
deriving Repr, Inhabited

structure Picture where
  size : Size
  planes : Array Plane
  /-- What was wrong with the codestream and left nothing open. -/
  faults : List Fault := []
deriving Repr, Inhabited

/-- A tile put into the components of the image, of which each area is one of the same resolution (B-14). -/
def place (whole area : Area) (plane : Plane) (values : Array Int) : Plane :=
  let { component, width, height, values := all } := plane
  let all := area.height.fold (init := all) fun y _ all =>
    area.width.fold (init := all) fun x _ all =>
      all.setIfInBounds ((area.y0 + y - whole.y0) * width + (area.x0 + x - whole.x0)) (values[y * area.width + x]?.getD 0)
  { component, width, height, values := all }

/-- A component of which the last steps of the transform are left out: it has fewer resolution levels, and is the image of the last of these (5.3, B.5). -/
def TileComponent.reduced (own : TileComponent) (count : Nat) : TileComponent :=
  let left := own.choice.coding.levels - count
  { own with area := own.area.over (2 ^ (own.choice.coding.levels - left)) (2 ^ (own.choice.coding.levels - left)), levels := own.levels.take (left + 1) }

/-- A tile: its packets, and the samples that they give, without the last `reduction` steps of the transform. -/
def decodeTile (stream : Codestream) (index reduction : Nat) : Except Stop (Array (TileComponent × Array Int) × List Fault) := do
  let size := stream.size
  if size.tilesWide * size.tilesHigh ≤ index then throw (.wrong ⟨0, .jpeg2000 "A.4.2"⟩)
  let tile ← tileOf stream index
  let components := componentsOf size tile
  let packets ← readPackets size tile components
  let components := components.map (·.reduced reduction)
  let all ← components.zipIdx.mapM fun (own, c) => samplesOf tile.data own (packets.precincts.filter (·.component = c))
  let isWrong := all.any (·.2)
  let samples := all.map (·.1)
  let samples ← if tile.style.isTransformed then unmixed components samples else pure samples
  let faults := if isWrong then ⟨tile.place, .jpeg2000 "D.5"⟩ :: packets.faults else packets.faults
  let faults := if tile.choices.all (·.hasItsSteps) then faults else ⟨tile.place, .jpeg2000 "A.6.4"⟩ :: faults
  -- The three have as many bits as each other, too.
  let depths := (components.toList.take 3).map (·.component.bits)
  let faults := if tile.style.isTransformed && depths.any (· ≠ depths.headD 0) then ⟨tile.place, .jpeg2000 "G.2"⟩ :: faults else faults
  return (components.zipWith (bs := samples) fun own samples => (own, finished own.component samples), faults.reverse)

/-- A codestream (annex A), with no more samples than `most`. A tile of which nothing is there has only 0s. With a `reduction` the image has half as many
samples in both directions for each of its steps, and no more steps than the component with the fewest levels has (5.3). -/
def decode (data : ByteArray) (most : Nat) (first : Nat := 0) (last : Option Nat := none) (reduction : Nat := 0) : Except Stop Picture := do
  let (stream, _) ← readCodestream { data, pos := first, stop := last.getD data.size }
  let size := stream.size
  if needsMore stream then throw (.unsupported "JPEG 2000 with extensions (ITU-T T.801)")
  let tiles := (stream.parts.map (·.tile)).eraseDups
  let levels ← tiles.mapM fun index => return (← tileOf stream index).choices.foldl (init := reduction) fun all own => min all own.coding.levels
  let reduction := levels.foldl min reduction
  let areas := size.components.map fun component => (component, (size.ofComponent component).over (2 ^ reduction) (2 ^ reduction))
  if most < (areas.toList.map fun (_, area) => area.width * area.height).sum then throw (.limit "decoded data")
  let planes : Array Plane := areas.map fun (component, area) =>
    { component, width := area.width, height := area.height, values := .replicate (area.width * area.height) 0 }
  let (planes, faults) ← tiles.foldlM (init := (planes, [])) fun (planes, faults) index => do
    let (own, more) ← decodeTile stream index reduction
    let planes := own.zipIdx.foldl (init := planes) fun planes ((own, values), c) => planes.modify c fun plane =>
      place ((areas[c]?.map (·.2)).getD default) own.area plane values
    return (planes, faults ++ more)
  -- Each tile has a part at least (B.11).
  let isWhole := !stream.isWhole || size.tilesWide * size.tilesHigh ≤ tiles.length
  return { size, planes, faults := stream.faults ++ disagreements stream ++ (if isWhole then [] else [⟨0, .jpeg2000 "B.11"⟩]) ++ faults }

end Pdf.Jpeg2000
