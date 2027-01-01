import Shaders.Glsl.Stage
import Shaders.Glsl.Uniforms
import Shaders.Render.Draw

/-!
# Drawing with OpenGL ES

A draw call of OpenGL ES 3.0 (§2.7 to §2.18, §3.1 to §3.6, §3.9.2 and §4.1) with the state that it is issued in: on the renderer of WebGPU, where the two do otherwise. The rows of an image go up here, as OpenGL ES has them. So a pixel's y is
that of a window, and `turned` mirrors what WebGPU says of up and down.
-/

namespace Shaders.Render.Gl

open Raster.Real Shaders.Wgsl Shaders.Glsl

/-! ## Primitives (§2.7.1) -/

inductive Mode where
  | points
  | lines
  | lineLoop
  | lineStrip
  | triangles
  | triangleStrip
  | triangleFan
deriving DecidableEq, Repr, Inhabited

/-- The vertices of each primitive. Those of a triangle in a strip go around as the first one does, and the last one of each is the vertex whose flat values count (§2.17). -/
def assemble {α : Type} (mode : Mode) (vl : List α) : List (List α) :=
  let a := vl.toArray
  let n := a.size
  let pick (indices : List Nat) : Option (List α) := indices.mapM (a[·]?)
  match mode with
  | .points => vl.map ([·])
  | .lines => (List.range (n / 2)).filterMap fun i => pick [2 * i, 2 * i + 1]
  | .lineStrip => (List.range (n - 1)).filterMap fun i => pick [i, i + 1]
  | .lineLoop => if n < 2 then [] else (List.range n).filterMap fun i => pick [i, (i + 1) % n]
  | .triangles => (List.range (n / 3)).filterMap fun i => pick [3 * i, 3 * i + 1, 3 * i + 2]
  | .triangleStrip => (List.range (n - 2)).filterMap fun i => pick (if i % 2 = 0 then [i, i + 1, i + 2] else [i + 1, i, i + 2])
  | .triangleFan => (List.range (n - 2)).filterMap fun i => pick [0, i + 1, i + 2]

/-! ## Vertex arrays (§2.8, §2.9) -/

/-- The types of the numbers in a vertex array (table 2.4). -/
inductive ArrayType where
  | byte
  | unsignedByte
  | short
  | unsignedShort
  | int
  | unsignedInt
  | fixed
  | float
  | halfFloat
  | packed
  | unsignedPacked
deriving DecidableEq, Repr, Inhabited

def ArrayType.bytes : ArrayType → Nat
  | .byte | .unsignedByte => 1
  | .short | .unsignedShort | .halfFloat => 2
  | _ => 4

def ArrayType.isPacked : ArrayType → Bool
  | .packed | .unsignedPacked => true
  | _ => false

/-- How an integer becomes a number for a shader. -/
inductive Conversion where
  /-- It stays an integer: `vertexAttribIPointer`. -/
  | integer
  | direct
  | normalized
deriving DecidableEq, Repr, Inhabited

/-- An attribute whose array is enabled. -/
structure VertexArray where
  contents : Buffer
  offset : Nat
  /-- How many bytes two elements are apart. -/
  stride : Nat
  size : Nat
  type : ArrayType
  conversion : Conversion
  divisor : Nat := 0
  location : Nat
deriving Inhabited

/-- One number of an array at a byte of its buffer. Equation 2.2 makes -1 of the least number of a signed type, too. -/
def numberAt (b : Buffer) (type : ArrayType) (conversion : Conversion) (byte : Nat) : Approx :=
  let cell (i : Nat) : Bits := b.bitsAt i
  let bits (count : Nat) : Nat × Bool :=
    let all := [cell (byte / 2), cell (byte / 2 + 1), cell (byte / 2 + 2)]
    let n := (all.map (·.value)).foldr (fun low rest => low + 2 ^ 16 * rest) 0 >>> (8 * (byte % 2))
    (n % 2 ^ (8 * count), (all.take ((byte % 2 + count + 1) / 2)).all fun f => f.within.all fun (low, high) => low = high)
  let signed (count n : Nat) : Int := if n ≥ 2 ^ (8 * count - 1) then (n : Int) - 2 ^ (8 * count) else n
  let count := type.bytes
  let isSigned : Bool := type ∈ [.byte, .short, .int]
  let integer : Approx :=
    let (n, isKnown) := bits count
    let v : Int := if isSigned then signed count n else n
    if isKnown then .ofInt v else .int v (if isSigned then -(2 : Int) ^ (8 * count - 1) else 0) (if isSigned then (2 : Int) ^ (8 * count - 1) - 1 else (2 : Int) ^ (8 * count) - 1)
  let quotientOf (x : Approx) (most : Nat) : Approx := match x with
    | .int n low high =>
      let of (n : Int) : Interval := quotient 64 (greatest (n : Dyadic) (-(most : Dyadic))) (most : Dyadic)
      .float (roundNearest binary32 (of n).middle) (roundedRange binary32 ⟨(of low).low, (of high).high⟩) none
    | x => x
  match type with
  | .float => if byte % 4 = 0 then match b.scalar .f32 (byte / 2) with
      | .float v range _ => .float v range none
      | x => x
    else scalarOf .f32 (Bits.ofInt 32 (bits 4).1 (bits 4).1 (bits 4).1)
  | .halfFloat => match (if byte % 2 = 0 then b.scalar .f16 (byte / 2) else scalarOf .f16 (Bits.ofInt 16 (bits 2).1 (bits 2).1 (bits 2).1)) with
    | .float v range _ => .float v range none
    | x => x
  | .fixed => match integer with
    | .int n low high =>
      let n := if n ≥ 2 ^ 31 then n - 2 ^ 32 else n
      let of (n : Int) : Dyadic := (n : Dyadic) * twoTo (-16)
      .float (roundNearest binary32 (of n)) (if low = high then roundedRange binary32 (.point (of n)) else none) none
    | x => x
  | _ => match conversion with
    | .integer => integer
    | .normalized => quotientOf integer (if isSigned then 2 ^ (8 * count - 1) - 1 else 2 ^ (8 * count) - 1)
    | .direct => (convertScalar false (if isSigned then .i32 else .u32) .f32 integer).toOption.getD (.any .f32)

/-- The four components of an element (§2.9.1, §2.9.2): what isn't there is 0, and the last one is 1. -/
def VertexArray.element (a : VertexArray) (index : Nat) : List Approx :=
  let start := a.offset + index * a.stride
  let isInteger := a.conversion = .integer
  let one : Approx := if isInteger then .ofInt 1 else .ofFloat 1
  let zero : Approx := if isInteger then .ofInt 0 else .ofFloat 0
  let own := if a.type.isPacked then
      match numberAt a.contents .unsignedInt .integer start with
      | .int n _ _ => [(0, 10), (10, 10), (20, 10), (30, 2)].map fun (first, bits) =>
        let v : Nat := (n.toNat >>> first) % 2 ^ bits
        let isSigned := a.type = .packed
        let v : Int := if isSigned ∧ v ≥ 2 ^ (bits - 1) then (v : Int) - 2 ^ bits else v
        let most : Nat := if isSigned then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1
        if a.conversion = .normalized then
          let q := quotient 64 (greatest (v : Dyadic) (-(most : Dyadic))) (most : Dyadic)
          .float (roundNearest binary32 q.middle) (roundedRange binary32 q) none
        else .ofFloat (v : Dyadic)
      | _ => []
    else (List.range a.size).map fun i => numberAt a.contents a.type a.conversion (start + i * a.type.bytes)
  own ++ ([zero, zero, zero, one] : List Approx).drop own.length

/-- The elements that a draw takes of an array. Those of an instance are one for several. -/
def VertexArray.indexFor (a : VertexArray) (vertex instance_ : Nat) : Nat := if a.divisor = 0 then vertex else instance_ / a.divisor

/-- A value for an attribute of the shader, from four components. -/
def attributeValue (type : Ty) (all : List Approx) : Value := match type with
  | .scalar s => .scalar s (all.headD (.zero s))
  | .vec (.is n) (.is s) => .vec s (all.take n)
  | _ => .array []

/-! ## Indices (§2.9.3) -/

/-- The index at a byte of a buffer with a type of 1, 2 or 4 bytes. -/
def indexAt (b : Buffer) (width byte : Nat) : Nat := match numberAt b (if width = 1 then .unsignedByte else if width = 2 then .unsignedShort else .unsignedInt) .integer byte with
  | .int n _ _ => n.toNat
  | _ => 0

/-- Lists of vertices, for the greatest index ends one and begins the next (§2.9.1) in WebGL 2 (§6.18). -/
def split (restart : Option Nat) (all : List Nat) : List (List Nat) :=
  all.foldr (init := [[]]) fun n lists => match lists with
    | first :: rest => if restart = some n then [] :: first :: rest else (n :: first) :: rest
    | [] => [[n]]

/-! ## The state of a draw -/

structure DrawState where
  /-- In a window, whose y goes up (§2.13.1), with the depths of `depthRange`. -/
  viewport : Viewport
  /-- The pixels that can be drawn to: the least x and y, and those behind the greatest. -/
  scissor : (Int × Int) × (Int × Int)
  isCounterClockwise : Bool := true
  cullsFront : Bool := false
  cullsBack : Bool := false
  discardsPrimitives : Bool := false
  samples : Nat := 1
  alphaToCoverage : Bool := false
  coverage : Option (Dyadic × Bool) := none
  targets : List (Option ColorTarget) := []
  depthStencil : Option DepthStencilState := none
  blendConstant : List Dyadic := [0, 0, 0, 0]
  stencilReference : Nat := 0
  /-- `ALIASED_POINT_SIZE_RANGE`. -/
  pointSizes : Dyadic × Dyadic := (1, 1024)
  /-- `EXT_depth_clamp`. -/
  clampsDepth : Bool := false
deriving Inhabited

/-- What a draw leaves. -/
structure DrawOutcome where
  attachments : Attachments
  /-- The vertices of each primitive, for transform feedback (§2.15.2). -/
  captured : List (List Shaders.Wgsl.Value) := []
  isUnsure : Bool := false
  errors : List DynamicError := []
  stopped : Option String := none

/-- The y of a window where the renderer's goes down: the image is upside down for it, and so is every place in it. Clip coordinates with the other sign of y are in the same place then. -/
def turned (c : Corner) : Corner := { c with y := c.y.neg }

/-- Clip coordinates whose depth is between 0 and w instead of between -w and w (§2.18): (z + w) / 2. -/
def shallow (c : Corner) : Corner := { c with z := (c.z.add c.w).times (twoTo (-1)) }

/-- A point with a size (§3.4.1, §3.4.2). It is there if its middle is between the near and the far plane. -/
def point (c : Corner) (size : Number) (vp : Viewport) (isMultisampled unclippedDepth : Bool) : Option Shape := do
  let (x, y) ← c.place? vp
  let depth ← c.z.div? c.w
  let divisor ← (Number.exact 1).div? c.w
  let isWithin := Decision.all (c.w.isPositive :: if unclippedDepth then [] else [c.z.isPositive, (c.w.sub c.z).isPositive])
  let half := size.value * twoTo (-1)
  let _ := isMultisampled
  return {
    box := ((floor (x - half) - 1, floor (y - half) - 1), (ceil (x + half) + 1, ceil (y + half) + 1))
    covers := fun _ px py =>
      let (dx, dy) := (abs (px - x), abs (py - y))
      let error := twoTo (-4) + (size.range.high - size.range.low)
      isWithin.and { holds := -half ≤ px - x ∧ px - x < half ∧ -half ≤ py - y ∧ py - y < half, isSure := !(abs (dx - half) ≤ error ∨ abs (dy - half) ≤ error) ∨ dx > half + error ∨ dy > half + error }
    depth := fun _ _ => some depth
    divisor := fun _ _ => some divisor
    interpolate := fun _ values _ _ => values.head? }

/-- Where a pixel is in a point (§3.4.1): from 0 to 1, to the right and down. -/
def pointCoordinate (x y size : Dyadic) (pixel : Int × Int) : Value :=
  let half := twoTo (-1)
  let of (d : Dyadic) : Approx := let q := quotient 60 (d + size * half) size; .float (roundNearest binary32 q.middle) (roundedRange binary32 (q.widen (twoTo (-10)))) none
  .vec .f32 [of ((pixel.1 : Dyadic) + half - x), of (-((pixel.2 : Dyadic) + half - y))]

/-- The size of a point, in the range that there is. -/
def sizeOf (s : DrawState) (v : Vertex) : Number := match v.outputs.lookup pointSizeLocation with
  | some (.scalar _ x) => match Number.of? x with
    | some n =>
      let held (x : Dyadic) : Dyadic := greatest s.pointSizes.1 (least s.pointSizes.2 x)
      ⟨held n.value, n.range.rising held⟩
    | none => .exact s.pointSizes.1
  | _ => .exact 1

/-- The primitives of some vertices, without those that are culled. -/
def primitivesOf (s : DrawState) (mode : Mode) (lists : List (List (Option Vertex))) : List (Primitive × Option (Dyadic × Dyadic × Dyadic)) :=
  let all := lists.flatMap (assemble mode)
  all.zipIdx.filterMap fun (vertices, index) => do
    let vertices ← vertices.mapM id
    let corners ← vertices.mapM Vertex.corner?
    let corners := corners.map fun c => shallow (turned c)
    let provoking := vertices.length - 1
    match corners, vertices with
    | [c], [v] =>
      let size := sizeOf s v
      let shape ← point c size s.viewport (s.samples > 1) s.clampsDepth
      let (x, y) ← c.place? s.viewport
      some ({ shape, vertices, index, isFront := { holds := true }, provoking }, some (x, y, size.value))
    | [a, b], _ => do
      let shape ← line a b s.viewport s.clampsDepth (some { samples := s.samples })
      some ({ shape, vertices, index, isFront := { holds := true }, provoking }, none)
    | _, _ => do
      let shape ← triangle corners s.viewport {} s.clampsDepth
      -- The mirrored triangle is seen the other way round.
      let isFront : Decision := { shape.isFront with holds := shape.isFront.holds ≠ s.isCounterClockwise }
      if (isFront.holds ∧ s.cullsFront) ∨ (!isFront.holds ∧ s.cullsBack) then none
      else some ({ shape, vertices, index, isFront, provoking }, none)

/-- Draw. `inputs` has what the vertex shader gets for each vertex of each list, by its place in `places`; `lists` the vertices of each list by their number there. -/
def draw (s : DrawState) (vertex fragment : ShaderStage) (mode : Mode) (lists : List (List Nat)) (inputs : List Input) (handles : List (String × Handle))
    (attachments : Attachments) (choices : Choices := {}) : DrawOutcome :=
  let first := invoke vertex inputs [] choices handles
  let vertices := (first.results.map fun v => v.map (vertexOf vertex)).toArray
  let results := first.results.toArray
  let captured := (lists.flatMap (assemble mode)).filterMap fun all => all.mapM fun i => (results[i]?).join
  let start : DrawOutcome := { attachments, captured, isUnsure := first.isUnsure, errors := first.errors, stopped := first.stopped }
  if start.stopped.isSome ∨ s.discardsPrimitives then start
  else
    let made := primitivesOf s mode (lists.map fun list => list.map fun i => (vertices[i]?).join)
    let primitives := (made.map (·.1)).toArray
    let points := (made.map (·.2)).toArray
    let state : MergeState := {
      targets := s.targets, depthStencil := s.depthStencil, alphaToCoverage := s.alphaToCoverage, blendConstant := s.blendConstant, stencilReference := s.stencilReference, viewport := s.viewport
      depths := some (0, 1), coverage := s.coverage }
    let places := (primitives.toList.zipIdx.map fun (one, i) => quadsOf i one.shape s.samples (isPerSample fragment) (rasterize one.shape s.samples s.scissor.1 s.scissor.2)).flatten
    let inputs := places.map fun place => match primitives[place.primitive]? with
      | none => {}
      | some one =>
        let own := fragmentInput fragment one s.viewport place.covered place.sample place.isCovered
        let coordinate := ((points[place.primitive]?).join.map fun (x, y, size) => pointCoordinate x y size place.covered.pixel).getD (.vec .f32 [.zero .f32, .zero .f32])
        { own with located := (pointCoordLocation, coordinate) :: own.located }
    let second := invoke fragment inputs [] choices handles
    let fragments := (places.zip (second.results.zip second.helpers)).filterMap fun (place, result, isHelper) => if isHelper then none else some (fragmentOf fragment place result)
    { start with
      attachments := fragments.foldl (fun all f => merge state primitives f all) attachments
      isUnsure := start.isUnsure || second.isUnsure
      errors := start.errors ++ second.errors
      stopped := second.stopped }

end Shaders.Render.Gl
