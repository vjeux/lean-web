import Shaders.Render.Rasterize

/-!
# Fragments

WebGPU §23.2.6 with §23.2.10, and what WGSL says of the inputs and outputs of a fragment shader (§13.3.1, §15.4): the quads of a primitive, what each invocation is given, and what it leaves for the attachments.
-/

namespace Shaders.Render

open Raster.Real Shaders.Wgsl

/-- An assembled primitive. -/
structure Primitive where
  shape : Shape
  /-- “primitiveVertices: refers to the list of vertex outputs forming the primitive”. -/
  vertices : List Vertex
  /-- WGSL §13.3.1.1.11: “Per-primitive index based on the number of primitives processed for the current instance since the beginning of the current draw operation. Begins at 0 and increments by 1 after every point,
  line, or triangle primitive is processed. Resets to 0 between each instance drawn. Restarting a strip primitive with the primitive restart value has no effect on the primitive index. The index is uniform across all
  fragments of the primitive.” -/
  index : Nat
  isFront : Decision
  /-- The vertex whose values an input has that is not interpolated. It is the first one in WebGPU, and the last one in OpenGL ES (its 3.0, §2.17). -/
  provoking : Nat := 0
  /-- Where the middle of a point of OpenGL ES is, and its size, for `gl_PointCoord`. -/
  point : Option (Dyadic × Dyadic × Dyadic) := none

/-! ## Interpolation (WGSL §13.3.1.4) -/

/-- How far an interpolated number can be off, as a part of the greatest that a vertex has. No text says how many digits it has. -/
def interpolationError : Dyadic := twoTo (-12)

/-- A component of a user-defined input at a place in the framebuffer: “perspective: Values are interpolated in a perspective correct manner.” “linear: Values are interpolated in a linear, non-perspective correct manner.” -/
def Primitive.at_ (p : Primitive) (isLinear : Bool) (values : List Approx) (x y : Dyadic) : Option Number := do
  let all ← values.mapM Number.of?
  let n ← p.shape.interpolate isLinear all x y
  let most := all.foldl (fun m v => greatest m v.range.abs.high) 0
  return if n.range.isPoint then n else { n with range := n.range.widen (most * interpolationError) }

/-- What a fragment has of a user-defined output of the vertices, by the attributes of the input. `samples` says which samples the primitive covers, and `sample` which one the invocation is for, if it is for one. -/
def Primitive.input (p : Primitive) (io : IoAttributes) (values : List Value) (pixel : Int × Int) (samples : List Decision) (sample : Option Nat) : Value :=
  let (type, sampling) := io.interpolates
  let first := (values[p.provoking]?).getD (values.headD (.array []))
  let places := samplePositions samples.length
  let place (at_ : Dyadic × Dyadic) : Dyadic × Dyadic := ((pixel.1 : Dyadic) + at_.1, (pixel.2 : Dyadic) + at_.2)
  let center := place (twoTo (-1), twoTo (-1))
  if type = .flat then
    -- “flat: Values are not interpolated.” “first: The value is provided by the first vertex of the primitive.” “either: The value is provided by the first vertex or last vertex of the primitive. Whether the value comes from the
    -- first or last vertex is implementation dependent.”
    if sampling = .either then first.join (values.getLastD first) else first
  else
    let (own, others) : (Dyadic × Dyadic) × List (Dyadic × Dyadic) := match sampling with
      -- “centroid: Interpolation is performed at a point that lies within all the samples covered by the fragment within the current primitive. This value is the same for all samples in the primitive.”
      | .centroid =>
        let covered := (places.zip samples).filter fun (_, d) => d.isPossible
        if samples.all fun d => d.holds then (center, covered.map fun (at_, _) => place at_)
        else match covered.find? (·.2.holds) with
          | some (at_, _) => (place at_, center :: covered.map fun (at_, _) => place at_)
          | none => (center, covered.map fun (at_, _) => place at_)
      -- “sample: Interpolation is performed per sample. The fragment shader is invoked once per sample when this attribute is applied.”
      | .sample => (place (places.getD (sample.getD 0) (twoTo (-1), twoTo (-1))), [])
      -- “center: Interpolation is performed at the center of the pixel.”
      | _ => (center, [])
    let component (s : Scalar) (all : List Approx) : Approx := match p.at_ (type = .linear) all own.1 own.2 with
      | none => .any s
      | some n =>
        let n := others.foldl (fun n (x, y) => match p.at_ (type = .linear) all x y with | some other => n.hull other.range | none => n) n
        n.toApprox ((s.format?).getD binary32)
    match first with
    | .scalar s _ => .scalar s (component s (values.filterMap fun | .scalar _ x => some x | _ => none))
    | .vec s all => .vec s ((List.range all.length).map fun i => component s (values.filterMap fun | .vec _ all => all[i]? | _ => none))
    | v => v

/-! ## The inputs of an invocation -/

/-- “Compute depth by linearly mapping [0,1] to the viewport depth range: depth(n) = vp.minDepth + n.z × ( vp.maxDepth - vp.minDepth )”. (§23.2.5) -/
def Viewport.depthOf (vp : Viewport) (z : Number) : Number := (Number.exact vp.minDepth).add (z.times (vp.maxDepth - vp.minDepth))

/-- The depth of a primitive at a place, “i.e. between the [[viewport]] minDepth and maxDepth”. -/
def Primitive.depth (p : Primitive) (vp : Viewport) (x y : Dyadic) : Option Number := (p.shape.depth x y).map fun z =>
  let n := vp.depthOf z
  { n with range := n.range.widen (n.range.abs.high * twoTo (-22)) }

/-- “Fragment shaders must run once per-sample if either the sample_index builtin or sample interpolation sampling is used and contributes to the shader output. Otherwise fragment shaders may run once per-pixel with the result broadcast
out to each of the samples included in the final sample mask.” (§23.2.10) -/
def isPerSample (stage : ShaderStage) : Bool :=
  let all := stage.entry.parameters.flatMap fun p => dataOf stage.types p.name p.type p.io
  all.any fun d => d.io.builtin = some .sample_index ∨ d.io.interpolates.2 = .sample

/-- A mask with its bits, and all that it can be if some are not sure. -/
def maskOf (samples : List Decision) : Approx :=
  let bits (f : Decision → Bool) : Nat := samples.zipIdx.foldl (fun n (d, i) => if f d then n + 2 ^ i else n) 0
  -- A bit that is not sure moves the number between these two.
  .int (bits (·.holds)) (bits fun d => d.holds && d.isSure) (bits (·.isPossible))

/-- What an invocation is given: “position: vec4<f32>(rp.destination.position, rp.depth, rp.perspectiveDivisor). front_facing: rp.frontFacing. sample_index: rp.destination.sampleIndex. sample_mask: rp.coverageMask.”

WGSL §13.3.1.1.10, of `position`: “Input position of the current fragment rasterization point. Let rp be the RasterizationPoint for the fragment. Let vp be the [[viewport]] in effect for the draw command. Then fp is the computed input
position of the fragment rasterization point. Then schematically: fp.xy = rp.destination.position fp.z = rp.depth fp.w = rp.perspectiveDivisor In more detail: fp.x and fp.y are the interpolated x and y coordinates of the position the
current fragment rasterization point in the framebuffer. The framebuffer is a two-dimensional grid of pixels with the top-left at (0.0,0.0) and the bottom right at (vp.width, vp.height). Each pixel has an extent of 1.0 unit in each
of the x and y dimensions, and pixel centers are at (0.5,0.5) offset from integer coordinates. fp.z is the interpolated depth of the current fragment rasterization point. For example: depth 0 in normalized device coordinates maps to
fp.z = vp.minDepth, depth 1 in normalized device coordinates maps to fp.z = vp.maxDepth. fp.w is the perspective divisor for the fragment rasterization point, which is the interpolation of 1.0 ÷ vertex_w, where vertex_w is the w
component of the position output of the vertex shader. See WebGPU § 3.3 Coordinate Systems and WebGPU § 23.2.5 Rasterization.” The position of a FragmentDestination is “the 2D pixel position using framebuffer
coordinates” (§23.2.5), so an invocation for one sample has the middle of its pixel, too. The place of the sample is allowed: Chromium and Firefox give it to a shader that uses `sample_index` (docs/open-points.md). -/
def fragmentInput (stage : ShaderStage) (p : Primitive) (vp : Viewport) (c : Covered) (sample : Option Nat) (isCovered : Decision) : Input :=
  let half := twoTo (-1)
  let center : Dyadic × Dyadic := ((c.pixel.1 : Dyadic) + half, (c.pixel.2 : Dyadic) + half)
  let own : Dyadic × Dyadic := match sample.bind fun i => (samplePositions c.samples.length)[i]? with
    | some (x, y) => ((c.pixel.1 : Dyadic) + x, (c.pixel.2 : Dyadic) + y)
    | none => center
  let coordinate (a b : Dyadic) : Approx := .float (.finite a) (some ((Interval.point a).hull (.point b))) none
  let number (f : Dyadic → Dyadic → Option Number) : Approx := match f center.1 center.2, f own.1 own.2 with
    | some n, some other => (n.hull other.range).toApprox
    | _, _ => .any .f32
  let position : List Approx := [coordinate center.1 own.1, coordinate center.2 own.2, number (p.depth vp), number p.shape.divisor]
  -- “There are two possible values for the bitmask: The bitmask has a 1 bit set for every sample covered by the fragment.” “The bitmask has only 1 bit set, corresponding to the sample being processed by the current fragment shader invocation.
  -- That is, the bitmask is (1 << sample_index), as if using the sample_index built-in input.” “A bit will be set to 1 only if the sample is covered by the primitive being rendered. Bits with index sampleCount and above are always set to zero.”
  let mask : Approx := match sample, maskOf c.samples with
    | some i, .int n low high => .int n (min low (2 ^ i)) (max high (2 ^ i))
    | _, m => m
  let builtins : Inputs := [(.position, .vec .f32 position), (.front_facing, .scalar .bool (.bool p.isFront.holds p.isFront.isSure)), (.sample_index, .scalar .u32 (.ofInt (sample.getD 0))),
    (.sample_mask, .scalar .u32 mask), (.primitive_index, .scalar .u32 (.ofInt p.index))]
  let located := (stage.entry.parameters.flatMap fun x => dataOf stage.types x.name x.type x.io).filterMap fun d => d.io.location.map fun location =>
    (location, p.input d.io (p.vertices.filterMap fun v => v.outputs.lookup location) c.pixel c.samples sample)
  { builtins, located, isHelper := !isCovered.isPossible, isElsewhere := isCovered.isPossible && !isCovered.holds }

/-! ## Quads -/

/-- An invocation of the fragment shader for a primitive: its pixel, and its sample if it is for one. -/
structure Place where
  covered : Covered
  sample : Option Nat := none
deriving Repr, Inhabited

/-- Whether a pixel, or the one sample of it, is a part of the primitive. -/
def Place.isCovered (p : Place) : Decision := match p.sample with
  | none => p.covered.isCovered
  | some i => p.covered.samples.getD i { holds := false }

/-- The invocations for the pixels of a primitive, four for each quad. WGSL §15.4: “Invocations in the fragment shader stage are divided into 2x2 grids of invocations with neighbouring positions in the X and Y dimensions.” “Ordinarily, fragment
processing creates one invocation of a fragment shader for each RasterizationPoint produced by rasterization. Sometimes there may be insufficient RasterizationPoints to fully populate a quad, for example at the edge of a graphics primitive. When a
quad has only 1, 2, or 3 invocations corresponding to RasterizationPoints, fragment processing will create a helper invocation for each unpopulated position in the quad.” The grid begins at the first pixel of the framebuffer here. -/
def quadsOf (s : Shape) (samples : Nat) (perSample : Bool) (pixels : List Covered) : List Place :=
  let half (n : Int) : Int := n / 2
  let quads := (pixels.map fun c => (half c.pixel.1, half c.pixel.2)).eraseDups
  let byPixel : Std.HashMap (Int × Int) Covered := .ofList (pixels.map fun c => (c.pixel, c))
  quads.flatMap fun (i, j) =>
    let four := [(2 * i, 2 * j), (2 * i + 1, 2 * j), (2 * i, 2 * j + 1), (2 * i + 1, 2 * j + 1)].map fun pixel =>
      -- What is outside of the scissor's rectangle is there only for its neighbors.
      (byPixel[pixel]?).getD { coverOf s samples pixel with samples := List.replicate (samplePositions samples).length { holds := false } }
    if perSample then
      (List.range (samplePositions samples).length).flatMap fun k =>
        let all : List Place := four.map fun covered => { covered, sample := some k }
        if all.any (·.isCovered.isPossible) then all else []
    else four.map fun covered => { covered }

/-! ## What an invocation leaves -/

/-- “This stage produces a Fragment for each RasterizationPoint”. -/
structure Fragment where
  pixel : Int × Int
  /-- “coverageMask refers to multisample coverage mask”: the samples that it is for, but for the masks of the pipeline and the shader. -/
  samples : List Decision
  /-- “colors refers to the list of color values, one for each target in colorAttachments.” By the location, and by `blend_src`. -/
  colors : List ((Nat × Nat) × Value) := []
  /-- The output `frag_depth`. -/
  depth : Option (Approx × Option DepthMode) := none
  /-- The output `sample_mask`. -/
  mask : Option Approx := none
deriving Repr, Inhabited

/-- What the fragment shader has for a place, if the place is not only there for others. “If the fragment issued discard, return null.” WGSL §15.4: “The Entry point return value will not be further processed downstream in the GPURenderPipeline.” -/
def fragmentOf (stage : ShaderStage) (p : Place) (result : Option Value) : Fragment :=
  let all := (result.map (outputsOf stage)).getD []
  let samples := match p.sample with
    | none => p.covered.samples
    | some k => p.covered.samples.zipIdx.map fun (d, i) => if i = k then d else { holds := false }
  { pixel := p.covered.pixel, samples
    colors := all.filterMap fun (io, v) => io.location.map fun n => ((n, io.blendSource.getD 0), v)
    depth := (all.find? (·.1.builtin = some .frag_depth)).bind fun (io, v) => (v.scalars.head?).map fun (_, x) => (x, io.depth)
    mask := (all.find? (·.1.builtin = some .sample_mask)).bind fun (_, v) => (v.scalars.head?).map (·.2) }

end Shaders.Render
