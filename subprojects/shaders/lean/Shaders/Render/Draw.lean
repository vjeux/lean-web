import Shaders.Render.Paint

/-!
# Drawing

`render`, “the main rendering algorithm” of WebGPU §23.2: a draw call with the state that it is issued in, from the vertices to the attachments. A compute shader is run by `Shaders.Wgsl.dispatch` (§23.1).
-/

namespace Shaders.Render

open Raster.Real Shaders.Wgsl

/-! ## What is bound -/

/-- What a shader finds at a group and a binding (§8.2): a part of a buffer, a texture or a sampler. -/
inductive Resource where
  | buffer (is : Buffer)
  | handle (is : Handle)
deriving Repr, Inhabited

/-- Resources “under group index and binding GPUBindGroupLayoutEntry.binding”. -/
abbrev Bindings := List ((Nat × Nat) × Resource)

/-- The resources of a stage by the names of its variables: those that are bound, and the immediate data. -/
def resourcesOf (stage : ShaderStage) (all : Bindings) (immediates : Buffer) : List (String × Buffer) × List (String × Handle) :=
  let named := stage.variables.filterMap fun v =>
    if v.space = .immediate then some (v.name, Resource.buffer immediates) else (v.binding.bind (all.lookup ·)).map (v.name, ·)
  (named.filterMap fun | (n, .buffer b) => some (n, b) | _ => none, named.filterMap fun | (n, .handle h) => some (n, h) | _ => none)

/-- The bindings after a run of a stage. -/
def Bindings.after (all : Bindings) (stage : ShaderStage) (o : Outcome) : Bindings := all.map fun (place, r) =>
  match stage.variables.find? (·.binding = some place), r with
  | some v, .buffer b => (place, .buffer ((o.buffers.lookup v.name).getD b))
  | some v, .handle (.texture t) => (place, .handle (.texture ((o.textures.lookup v.name).getD t)))
  | _, r => (place, r)

/-! ## The pipeline and the state -/

/-- `GPUCullMode`: “Front-facing polygons are discarded.” “Back-facing polygons are discarded.” -/
inductive Cull where
  | none
  | front
  | back
deriving DecidableEq, Repr, Inhabited

/-- `GPURenderPipeline` (§10.3), for what is computed with it: WGSL §13.1, “A draw command uses a GPURenderPipeline to run a multi-stage process with two programmable stages among other fixed-function stages”. A stage
can be something else than one that runs: what it is to be made of. -/
structure PipelineOf (Stage : Type) where
  /-- “A vertex shader stage maps input attributes for a single vertex into output attributes for the vertex.” (WGSL §13.1) -/
  vertex : Stage
  /-- “A fragment shader stage processes each fragment, possibly producing a fragment output.” (WGSL §13.1) Without one “fragment.colors is empty”: “In no-color-output mode, pipeline does not produce any color attachment outputs.” (§23.2.8) -/
  fragment : Option Stage := .none
  topology : Topology := .triangleList
  stripIndexFormat : Option IndexFormat := .none
  /-- `frontFace` is "ccw": “Polygons with vertices whose framebuffer coordinates are given in counter-clockwise order are considered front-facing.” Without it they are so “in clockwise order”. -/
  isCounterClockwise : Bool := true
  cull : Cull := .none
  /-- “If true, indicates that depth clipping is disabled.” -/
  unclippedDepth : Bool := false
  /-- “count: Number of samples per pixel.” -/
  samples : Nat := 1
  sampleMask : Nat := 0xFFFFFFFF
  alphaToCoverage : Bool := false
  targets : List (Option ColorTarget) := []
  depthStencil : Option DepthStencilState := .none

abbrev RenderPipeline := PipelineOf ShaderStage

/-- `RenderState` (§17.2): what is set in a pass when a draw is issued. -/
structure RenderState where
  viewport : Viewport
  /-- `[[scissorRect]]`: the first pixel, and the one behind the last. -/
  scissor : (Int × Int) × (Int × Int)
  blendConstant : List Dyadic := [0, 0, 0, 0]
  stencilReference : Nat := 0
  indexBuffer : Option IndexBuffer := .none
  vertexBuffers : List VertexBuffer := []
  bindings : Bindings := []
  immediates : Buffer := #[]

/-- What a draw leaves. -/
structure RenderOutcome where
  attachments : Attachments
  bindings : Bindings
  /-- WGSL §2.2: if there is one, “the program may not behave as described in the rest of this specification.” -/
  errors : List DynamicError := []
  /-- Whether another way was allowed that is not between the bounds. -/
  isUnsure : Bool := false
  stopped : Option String := .none
deriving Repr, Inhabited

/-! ## A draw -/

/-- Some primitives of a draw, each with its number and the indices of its vertices, and all of these indices once, with the place of each. -/
structure Batch where
  primitives : List (List Nat × Nat) := []
  indices : Array Nat := #[]
  places : Std.HashMap Nat Nat := {}

/-- The batch with more vertices. -/
private def Batch.with (b : Batch) (vertices : List Nat) : Batch :=
  vertices.foldl (init := b) fun { primitives, indices, places } v =>
    let place := indices.size
    let (isThere, places) := places.containsThenInsertIfNew v place
    { primitives, indices := if isThere then indices else indices.push v, places }

/-- `assemble primitives` for all lists of vertices of an instance, as batches of up to `size` primitives. A batch has the vertices that it needs, and one that two batches have runs in both: “The target platform caches the results of vertex
shader invocations. There is no guarantee that any vertexIndex that repeats more than once will result in multiple invocations. Similarly, there is no guarantee that a single vertexIndex will only be processed once.” (§23.2.2) The vertices that
are in no primitive have a batch without one, for the shader runs for them, too. -/
def batchesOf (t : Topology) (lists : List (List Nat)) (size : Nat := 1024) : List Batch :=
  let all := (lists.flatMap (assemble t)).zipIdx.toArray
  let batches := (List.range ((all.size + size - 1) / max size 1)).map fun i =>
    let own := (all.extract (i * size) ((i + 1) * size)).toList
    ({ primitives := own } : Batch).with (own.flatMap (·.1))
  let inPrimitives : Std.HashSet Nat := batches.foldl (fun all b => b.indices.foldl .insert all) {}
  let others := lists.flatMap fun list => list.filter (!inPrimitives.contains ·)
  if others.isEmpty then batches else batches ++ [({} : Batch).with others]

/-- What a draw has done up to now: what its vertex shader left, and what its primitives did. -/
structure Drawn where
  vertices : Ran
  painted : Painted
  /-- Whether a vertex has a position with a `w` of 0. -/
  hasNoPosition : Bool := false
  /-- Whether something about a primitive is not known. -/
  isUnsure : Bool := false

/-- The primitive of some vertices, unless it is clipped away or culled, with whether something about it is not known. WGSL §13.1: “Fixed-function stages map vertices into graphic primitives (such as triangles) which are then rasterized to
produce rasterization fragments.” -/
def primitiveOf (p : RenderPipeline) (vp : Viewport) (l : Latitude) (vertices : List Vertex) (index : Nat) : Option Primitive × Bool :=
  match vertices.mapM Vertex.corner? with
  | none => (none, true)
  | some corners =>
    -- A vertex that may lie in the plane of the eye, or behind it, is not known well enough.
    let isUnsure := corners.any fun c => c.w.range.has 0 && !c.w.range.isPoint
    match shapeOf corners vp l p.unclippedDepth with
    | none => (none, isUnsure)
    | some shape =>
      let isFront : Decision := if !shape.isPolygon ∨ p.isCounterClockwise then shape.isFront else { shape.isFront with holds := !shape.isFront.holds }
      let isCulled := shape.isPolygon && match p.cull with | .none => false | .front => isFront.holds | .back => !isFront.holds
      let isUnsure := isUnsure || (shape.isPolygon && p.cull ≠ .none && !isFront.isSure)
      (if isCulled then none else some { shape, vertices, index, isFront }, isUnsure)

/-- Draw the primitives of a batch for an instance: their vertices, and then one primitive after the other. -/
def Drawn.and (drawn : Drawn) (p : RenderPipeline) (s : RenderState) (l : Latitude) (choices : Choices) (painting : Painting) (types : List (Nat × Ty)) (index : Nat) (b : Batch) : Drawn :=
  if drawn.vertices.stopped.isSome then drawn
  else
    let ran := drawn.vertices.invoke p.vertex choices b.indices.size fun n => vertexInput s.vertexBuffers types (b.indices.getD n 0) index
    let vertices := ran.results.map fun v => v.map (vertexOf p.vertex)
    let drawn : Drawn := { drawn with
      vertices := ran
      hasNoPosition := drawn.hasNoPosition || vertices.any fun v => v.any fun v => match v.position with | [_, _, _, .float (.finite w) _ _] => w = 0 | _ => false }
    b.primitives.foldl (init := drawn) fun { vertices := ran, painted, hasNoPosition, isUnsure } (own, number) =>
      let (one, isUnknown) := primitiveOf p s.viewport l (own.filterMap fun v => (b.places[v]?).bind fun place => (vertices[place]?).join) number
      { vertices := ran, painted := match one with | some one => painted.and painting one | none => painted, hasNoPosition, isUnsure := isUnsure || isUnknown }

/-- `render`: “Resolve indices.” “Process vertices.” “Assemble primitives.” “Clip primitives.” “Rasterize.” “Process fragments.” “Write pixels.” The fragment shader has the bindings as they are before the draw, for a vertex shader writes nothing:
“If entry.visibility includes VERTEX”, “entry.buffer.type must be "uniform" or "read-only-storage"” and “entry.storageTexture.access must be "read-only"” (§8.1.1). -/
def draw (p : RenderPipeline) (s : RenderState) (call : DrawCall) (attachments : Attachments) (l : Latitude := {}) (choices : Choices := {}) : RenderOutcome :=
  let lists := if call.instanceCount = 0 then [] else resolveIndices call s.indexBuffer (if p.topology.isStrip then p.stripIndexFormat else none)
  let batches := batchesOf p.topology lists
  -- An instance without a vertex does nothing, and a draw can ask for 4,294,967,295 of them.
  let instanceCount := if batches.isEmpty then 0 else call.instanceCount
  let types := (locatedOf p.vertex.types p.vertex.entry .input).map fun (n, d) => (n, d.type)
  -- “Optionally (implementation-defined), empty vertexIndexList and return, cancelling the draw call.”
  let isOutside := instanceCount.any fun i _ => batches.any fun b => b.indices.any fun v => s.vertexBuffers.any (·.isOutside v (call.instance i))
  let start (stage : ShaderStage) : Ran := let (buffers, handles) := resourcesOf stage s.bindings s.immediates; Ran.start stage buffers handles choices
  let state : MergeState := {
    targets := p.targets, depthStencil := p.depthStencil, sampleMask := p.sampleMask, alphaToCoverage := p.alphaToCoverage
    blendConstant := s.blendConstant, stencilReference := s.stencilReference, viewport := s.viewport, latitude := l }
  let painting : Painting := {
    state, samples := p.samples, scissor := s.scissor
    shading := p.fragment.map fun stage => { stage, choices, input := fun one place => fragmentInput stage one s.viewport place.covered place.sample place.isCovered } }
  let drawn := instanceCount.fold (init := ({ vertices := start p.vertex, painted := { attachments, ran := p.fragment.map start } } : Drawn)) fun i _ drawn =>
    batches.foldl (init := drawn) fun drawn b => drawn.and p s l choices painting types (call.instance i) b
  let first := outcomeOf p.vertex drawn.vertices
  let errors := first.errors ++ if drawn.hasNoPosition then [.noPosition] else []
  let bindings := s.bindings.after p.vertex first
  let isUnsure := first.isUnsure || isOutside || drawn.isUnsure
  match p.fragment, drawn.painted.ran with
  | some stage, some ran =>
    let second := outcomeOf stage ran
    { attachments := drawn.painted.attachments, bindings := bindings.after stage second, errors := errors ++ second.errors.filter (!errors.contains ·), isUnsure := isUnsure || second.isUnsure
      stopped := first.stopped <|> second.stopped }
  | _, _ => { attachments := drawn.painted.attachments, bindings, errors, isUnsure, stopped := first.stopped }

/-- What is known of an attachment after a draw, against the texels that something else has there. -/
def RenderOutcome.check (o : RenderOutcome) (a : Attachment) (output : Array Nat) : Verdict :=
  if !o.errors.isEmpty ∨ o.isUnsure ∨ o.stopped.isSome then .consistentWithBounds else a.image.compare a.level output

end Shaders.Render
