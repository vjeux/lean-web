import Shaders.Render.Names
import Web.Gpu.Memory
import Web.Gpu.Texel

/-!
# Draws and dispatches

“Draw instanceCount instances […] with the states from bindingState and renderState” (WebGPU §17.2.1) and “Execute a grid of workgroups” (§16.1): the steps make a Record of what a draw or a dispatch works with
(`spec-data/webgpu/20261116/draws.notation`), and here it becomes what `Shaders.Render.draw` and `Shaders.Wgsl.dispatch` take. What they leave is written where the steps keep it: in the Data Blocks of buffers and
of the images of textures.
-/

namespace Web.Gpu

open Ecma Shaders.Wgsl Shaders.Render Shaders.Render.Names

variable {M : Model}

/-! ## Reading the store -/

/-- What a step of a reading says when it isn't there. -/
def need {α : Type} (what : String) : Option α → Except String α
  | some a => .ok a
  | none => .error what

/-- A Number or a mathematical value, exact. -/
def numberOf (v : Value M) : Option Dyadic := scalarOf.dyadicOf v

def integerOf (v : Value M) : Option Int := (numberOf v).map Raster.Real.truncate

def naturalOf (v : Value M) : Option Nat := (integerOf v).bind fun n => if n < 0 then none else some n.toNat

def wordOf : Value M → Option String
  | .str s => some (text s)
  | _ => none

def flagOf : Value M → Option Bool
  | .bool b => some b
  | _ => none

def recordOf : Value M → Option Ref
  | .record r => some r
  | _ => none

def itemsOf (σ : M.Store) : Value M → Option (List (Value M))
  | .list r => some (M.elems σ r)
  | _ => none

/-- A member of a dictionary, which is an ordered map (Infra §5.2). -/
def member? (σ : M.Store) (map : Ref) (key : String) : Option (Value M) := do
  let entries ← itemsOf σ (M.field σ map n%"entries")
  entries.findSome? fun entry => do
    let entry ← recordOf entry
    if wordOf (M.field σ entry n%"key") = some key then some (M.field σ entry n%"value") else none

/-- A member that is a dictionary itself. -/
def dictionary? (σ : M.Store) (map : Ref) (key : String) : Option Ref := (member? σ map key).bind recordOf

/-- One of some values by its name in an enumeration of the interface. -/
def nameIn {α : Type} (all : List (String × α)) (v : Value M) : Option α := (wordOf v).bind fun s => List.lookup s all

/-- A member that doesn't have to be there. One that is there and can't be read stops the run: Web IDL's conversions give no page a way to that. -/
def optional {α : Type} (σ : M.Store) (map : Ref) (key : String) (read : Value M → Option α) : Except String (Option α) := match member? σ map key with
  | none => .ok none
  | some v => some <$> need s!"a value of {key}" (read v)

/-- A member, or the value that the interface gives it where it isn't there. -/
def memberOr {α : Type} (σ : M.Store) (map : Ref) (key : String) (read : Value M → Option α) (default : α) : Except String α := (·.getD default) <$> optional σ map key read

/-! ## Memory -/

/-- Some bytes of an allocation. -/
def bytesIn (σ : M.Store) (memory : Ref) (offset count : Nat) : Option (List Nat) := (memoryOf σ memory).bind fun m => m.read σ offset count

/-- All bytes of an allocation. -/
def allBytesIn (σ : M.Store) (memory : Ref) : Option (List Nat) := (memoryOf σ memory).bind fun m => m.read σ 0 m.size

/-- Bytes into an allocation, whose end they don't pass: they are as many as were read from there. -/
def storeAt (memory : Ref) (offset : Nat) (bytes : List Nat) (σ : M.Store) : Except String M.Store := need "a place for bytes in an allocation" ((memoryOf σ memory).bind fun m => m.write offset bytes σ)

/-- The contents of a buffer as a shader has them. -/
def bufferOf (bytes : List Nat) : Buffer := go #[] bytes
where
  go (out : Buffer) : List Nat → Buffer
    | [] => out
    | [a] => out.push (.bits a)
    | a :: b :: rest => go (out.push (.bits (a + 256 * b))) rest

/-- The bytes of a buffer: of a number that can be several, the one that the run went on with. -/
def bytesOfBuffer (b : Buffer) (count : Nat) : List Nat := (List.range count).map fun i =>
  let n := (b.bitsAt (i / 2)).value
  if i % 2 = 0 then n % 256 else n / 256

/-- The image of a subresource: where its bytes are, how many texels it has, and how many bytes the samples of one have together. -/
structure Plane where
  block : Ref
  columns : Nat
  rows : Nat
  slices : Nat
  size : Nat
  /-- Its size in texels, which a format with blocks fills up to whole ones: the “logical miplevel-specific texture extent” (§6.1). -/
  width : Nat
  height : Nat

def planeOf (σ : M.Store) (r : Ref) : Option Plane := do
  return {
    block := ← recordOf (M.field σ r n%"data"), columns := ← naturalOf (M.field σ r n%"columns"), rows := ← naturalOf (M.field σ r n%"rows")
    slices := ← naturalOf (M.field σ r n%"slices"), size := ← naturalOf (M.field σ r n%"size")
    width := ← naturalOf (M.field σ r n%"width"), height := ← naturalOf (M.field σ r n%"height") }

/-- The texels of some slices of an image. -/
def Plane.texels (p : Plane) (σ : M.Store) (samples first count : Nat) : Option (Array Texel) := do
  let slice := p.columns * p.rows * p.size
  let bytes := (← bytesIn σ p.block (first * slice) (count * slice)).toArray
  let width := p.size / samples
  return Array.ofFn fun (i : Fin (p.columns * p.rows * samples * count)) => .bits ((List.range width).foldr (fun k rest => rest * 256 + bytes.getD (i.val * width + k) 0) 0)

/-- The texels of an image whose format has them in blocks. -/
def Plane.decoded (p : Plane) (σ : M.Store) (b : Blocks) : Option (Array Texel) := do
  let slices ← (List.range p.slices).mapM fun i => p.texels σ 1 i 1
  return slices.foldl (init := #[]) fun all blocks => all ++ b.image p.columns p.width p.height (blocks.map fun
    | .bits n => n
    | _ => 0)

/-- Texels into an image, from a slice on. -/
def Plane.put (p : Plane) (layout : TexelFormatLayout) (first : Nat) (texels : List Texel) (σ : M.Store) : Except String M.Store :=
  storeAt p.block (first * (p.columns * p.rows * p.size)) (texels.flatMap layout.bytesOf) σ

/-! ## Resources (§8.2) -/

/-- The images of a view: those of each of its layers, for each of its levels. -/
def planesOf (σ : M.Store) (r : Ref) : Option (List (List Plane)) := do
  (← itemsOf σ (M.field σ r n%"levels")).mapM fun level => do (← itemsOf σ level).mapM fun image => do planeOf σ (← recordOf image)

/-- What a shader sees of a texture view. -/
def imageOf (σ : M.Store) (r : Ref) : Except String Image := do
  let format ← need "a format" (wordOf (M.field σ r n%"format"))
  let blocks := Blocks.named? format
  let layout ← need s!"a texture with the format {format}" (if blocks.isSome then some Blocks.layout else TexelFormatLayout.named? format)
  let samples ← need "a sample count" (naturalOf (M.field σ r n%"samples"))
  let planes ← need "the images of a texture" (planesOf σ r)
  let levels ← need "the texels of a texture" (planes.mapM fun layers => do
    let texels ← layers.mapM fun p => match blocks with
      | some b => p.decoded σ b
      | none => p.texels σ samples 0 p.slices
    let p ← layers.head?
    return { size := (p.width, p.height, p.slices), texels := texels.foldl (· ++ ·) #[] : Level })
  let dimension ← need "a dimension" (nameIn dimensions (M.field σ r n%"dimension"))
  let swizzle ← need "a swizzle" ((wordOf (M.field σ r n%"swizzle")).bind fun s => s.toList.mapM fun c => List.lookup c channels)
  let isFilterable ← need "whether it is filterable" (flagOf (M.field σ r n%"is filterable"))
  return { layout, dimension, layers := (planes.head?.map (·.length)).getD 1, samples, levels := levels.toArray, isFilterable, swizzle }

/-- A sampler from its descriptor (§7.1.1). “Most implementations support maxAnisotropy values in range between 1 and 16, inclusive. The used value of maxAnisotropy will be clamped to the maximum value that the
platform supports.” It is 16 here. -/
def samplerOf (σ : M.Store) (d : Ref) : Except String SamplerState := do
  let address (key : String) : Except String AddressMode := memberOr σ d key (nameIn addressModes) .clampToEdge
  let filter (key : String) : Except String FilterMode := memberOr σ d key (nameIn filterModes) .nearest
  return {
    addressModes := (← address "addressModeU", ← address "addressModeV", ← address "addressModeW")
    magnify := ← filter "magFilter", minify := ← filter "minFilter", mipmap := ← filter "mipmapFilter"
    leastLevel := ← memberOr σ d "lodMinClamp" numberOf 0, greatestLevel := ← memberOr σ d "lodMaxClamp" numberOf 32
    compare := ← optional σ d "compare" (nameIn comparisons), mostAnisotropy := min 16 (← memberOr σ d "maxAnisotropy" naturalOf 1) }

/-- What is bound at a place, and the Record that says so. -/
structure Bound where
  place : Nat × Nat
  record : Ref
  resource : Resource

def boundOf (σ : M.Store) (v : Value M) : Except String Bound := do
  let r ← need "a binding" (recordOf v)
  let group ← need "a group" (naturalOf (M.field σ r n%"group"))
  let binding ← need "a binding number" (naturalOf (M.field σ r n%"binding"))
  let record ← need "WebGPU §6.5, an external texture in a shader" (recordOf (M.field σ r n%"resource"))
  let is (kind : Ecma.Name) : Bool := (M.kind σ record).any (Nat.beq · kind)
  let resource : Resource ←
    if is n%"shader buffer" then do
      let block ← need "a buffer" (recordOf (M.field σ record n%"block"))
      let offset ← need "an offset" (naturalOf (M.field σ record n%"offset"))
      let size ← need "a size" (naturalOf (M.field σ record n%"size"))
      pure (.buffer (bufferOf (← need "the contents of a buffer" (bytesIn σ block offset size))))
    else if is n%"shader texture" then return { place := (group, binding), record, resource := .handle (.texture (← imageOf σ record)) }
    else if is n%"shader sampler" then do pure (.handle (.sampler (← samplerOf σ (← need "a sampler" (recordOf (M.field σ record n%"descriptor"))))))
    else throw "a resource of another kind"
  return { place := (group, binding), record, resource }

def bindingsOf (all : List Bound) : Bindings := all.map fun b => (b.place, b.resource)

/-- What some stages have written to the resources, where the steps keep it. -/
def storeBindings (stages : List ShaderStage) (all : List Bound) (after : Bindings) (σ : M.Store) : Except String M.Store := (all.zip after).foldlM (init := σ) fun σ (b, _, r) => do
  let isWritten : Bool := stages.any fun stage => stage.variables.any fun v => v.binding = some b.place && match v.store with
    | .texture (.storage _ _ _ (.is mode)) => mode ≠ .read
    | _ => v.space = .storage ∧ v.access ≠ .read
  if !isWritten then return σ
  match r with
    | .buffer contents =>
      let block ← need "a buffer" (recordOf (M.field σ b.record n%"block"))
      let offset ← need "an offset" (naturalOf (M.field σ b.record n%"offset"))
      let size ← need "a size" (naturalOf (M.field σ b.record n%"size"))
      storeAt block offset (bytesOfBuffer contents size) σ
    | .handle (.texture t) =>
      (← need "the images of a texture" (planesOf σ b.record)).zip t.levels.toList |>.foldlM (init := σ) fun σ (layers, level) => layers.zipIdx.foldlM (init := σ) fun σ (p, i) =>
        let count := p.columns * p.rows * p.slices * t.samples
        p.put t.layout 0 (level.texels.extract (i * count) ((i + 1) * count)).toList σ
    | _ => throw "a resource that is written"

/-! ## Stages -/

/-- A stage from its Record: the source of its module, the name of its entry point, and its constants. -/
def shaderStageOf (σ : M.Store) (v : Value M) : Except String ShaderStage := do
  let r ← need "a stage" (recordOf v)
  let .str code := M.field σ r n%"code" | throw "the source of a module"
  let .str name := M.field σ r n%"name" | throw "the name of an entry point"
  let constants ← need "the constants of a stage" ((itemsOf σ (M.field σ r n%"constants")).bind (constantsOf σ))
  stageOf code name constants

/-! ## The state of a render pipeline (§10.3) -/

/-- `GPUBlendComponent`. -/
def blendComponentOf (σ : M.Store) (d : Ref) : Except String BlendComponent := do
  return {
    operation := ← memberOr σ d "operation" (nameIn blendOperations) .add, source := ← memberOr σ d "srcFactor" (nameIn blendFactors) .one
    destination := ← memberOr σ d "dstFactor" (nameIn blendFactors) .zero }

/-- `GPUColorTargetState`. -/
def targetOf (σ : M.Store) (d : Ref) : Except String ColorTarget := do
  let blend ← (← optional σ d "blend" recordOf).mapM fun blend => do
    let component (key : String) : Except String BlendComponent := do blendComponentOf σ (← need s!"the blending of {key}" (dictionary? σ blend key))
    return (← component "color", ← component "alpha")
  return { blend, writeMask := ← memberOr σ d "writeMask" naturalOf 0xF }

/-- `GPUStencilFaceState`. -/
def stencilFaceOf (σ : M.Store) (d : Option Ref) : Except String StencilFace := match d with
  | none => return {}
  | some d => do
    let operation (key : String) : Except String StencilOperation := memberOr σ d key (nameIn stencilOperations) .keep
    return { compare := ← memberOr σ d "compare" (nameIn comparisons) .always, fail := ← operation "failOp", depthFail := ← operation "depthFailOp", pass := ← operation "passOp" }

/-- `GPUDepthStencilState`. -/
def depthStencilOf (σ : M.Store) (d : Ref) : Except String DepthStencilState := do
  return {
    depthWrites := ← memberOr σ d "depthWriteEnabled" flagOf false, depthCompare := ← memberOr σ d "depthCompare" (nameIn comparisons) .always
    front := ← stencilFaceOf σ (← optional σ d "stencilFront" recordOf), back := ← stencilFaceOf σ (← optional σ d "stencilBack" recordOf)
    readMask := ← memberOr σ d "stencilReadMask" naturalOf 0xFFFFFFFF, writeMask := ← memberOr σ d "stencilWriteMask" naturalOf 0xFFFFFFFF
    bias := ← memberOr σ d "depthBias" Web.Gpu.integerOf 0, biasSlopeScale := ← memberOr σ d "depthBiasSlopeScale" numberOf 0, biasClamp := ← memberOr σ d "depthBiasClamp" numberOf 0 }

/-- `GPURenderPipelineDescriptor`, with the stages that are made already. A member that isn't there has the value that the interface gives it. -/
def pipelineOf (σ : M.Store) (d : Ref) (vertex : ShaderStage) (fragment : Option ShaderStage) : Except String RenderPipeline := do
  -- The two dictionaries have default values, which are empty.
  let primitive ← optional σ d "primitive" recordOf
  let multisample ← optional σ d "multisample" recordOf
  let inside {α : Type} (d : Option Ref) (key : String) (read : Value M → Option α) (default : α) : Except String α := match d with
    | none => return default
    | some d => memberOr σ d key read default
  let targets ← match ← optional σ d "fragment" recordOf with
    | none => pure []
    | some fragment => memberOr σ fragment "targets" (itemsOf σ) []
  return {
    vertex, fragment
    topology := ← inside primitive "topology" (nameIn topologies) .triangleList
    stripIndexFormat := ← inside primitive "stripIndexFormat" (some <$> nameIn indexFormats ·) none
    isCounterClockwise := ← inside primitive "frontFace" (nameIn frontFaces) true
    cull := ← inside primitive "cullMode" (nameIn cullModes) .none
    unclippedDepth := ← inside primitive "unclippedDepth" flagOf false
    samples := ← inside multisample "count" naturalOf 1
    sampleMask := ← inside multisample "mask" naturalOf 0xFFFFFFFF
    alphaToCoverage := ← inside multisample "alphaToCoverageEnabled" flagOf false
    -- A target is null where nothing is written.
    targets := ← targets.mapM fun
      | .null => return none
      | t => do return some (← targetOf σ (← need "a target" (recordOf t)))
    depthStencil := ← (← optional σ d "depthStencil" recordOf).mapM (depthStencilOf σ) }

/-! ## The state of a pass (§17.2) -/

/-- A vertex buffer (§10.3.7) with what is bound to its slot. -/
def vertexBufferOf (σ : M.Store) (v : Value M) : Except String VertexBuffer := do
  let r ← need "a vertex buffer" (recordOf v)
  let layout ← need "the layout of a vertex buffer" (recordOf (M.field σ r n%"layout"))
  let block ← need "a vertex buffer" (recordOf (M.field σ r n%"block"))
  let attributes ← (← need "the attributes of a vertex buffer" ((member? σ layout "attributes").bind (itemsOf σ))).mapM fun a => do
    let a ← need "an attribute" (recordOf a)
    let format ← need "a vertex format" ((member? σ a "format").bind wordOf)
    let format ← need s!"the vertex format {format}" (vertexFormat? format)
    let offset ← need "an offset" ((member? σ a "offset").bind naturalOf)
    let location ← need "a location" ((member? σ a "shaderLocation").bind naturalOf)
    return ({ format, offset, location } : VertexAttribute)
  return {
    contents := bufferOf (← need "the contents of a vertex buffer" (allBytesIn σ block)), offset := ← need "an offset" (naturalOf (M.field σ r n%"offset"))
    size := ← need "a size" (naturalOf (M.field σ r n%"size")), stride := ← need "a stride" ((member? σ layout "arrayStride").bind naturalOf)
    stepMode := ← memberOr σ layout "stepMode" (nameIn stepModes) .vertex, attributes }

def indexBufferOf (σ : M.Store) (r : Ref) : Except String IndexBuffer := do
  let block ← need "an index buffer" (recordOf (M.field σ r n%"block"))
  return {
    contents := bufferOf (← need "the contents of an index buffer" (allBytesIn σ block)), offset := ← need "an offset" (naturalOf (M.field σ r n%"offset"))
    size := ← need "a size" (naturalOf (M.field σ r n%"size")), format := ← need "an index format" (nameIn indexFormats (M.field σ r n%"format")) }

/-- An attachment: one slice of an image. -/
structure Target where
  plane : Plane
  slice : Nat
  attachment : Attachment

def attachmentOf (σ : M.Store) (samples : Nat) (v : Value M) : Except String (Option Target) := match v with
  | .record r => do
    let image ← need "the image of an attachment" (recordOf (M.field σ r n%"image"))
    let format ← need "a format" (wordOf (M.field σ r n%"format"))
    let layout ← need s!"an attachment with the format {format}" (TexelFormatLayout.named? format)
    let plane ← need "the image of an attachment" (planeOf σ image)
    let slice ← need "a slice" (naturalOf (M.field σ r n%"slice"))
    let texels ← need "the texels of an attachment" (plane.texels σ samples slice 1)
    return some { plane, slice, attachment := { image := { layout, samples, levels := #[{ size := (plane.columns, plane.rows, 1), texels }] } } }
  | _ => return none

def Target.put (t : Target) (a : Attachment) (σ : M.Store) : Except String M.Store := do
  t.plane.put a.image.layout t.slice (← need "the texels of an attachment" a.image.levels[0]?).texels.toList σ

/-- An attachment after a draw, for the one that there was. -/
def putBack (before : Option Target) (after : Option Attachment) (σ : M.Store) : Except String M.Store := match before, after with
  | some t, some a => t.put a σ
  | none, none => return σ
  | _, _ => throw "an attachment that is there before a draw and after it"

def drawCallOf (σ : M.Store) (r : Ref) : Option DrawCall := do
  return {
    count := ← naturalOf (M.field σ r n%"count"), instanceCount := ← naturalOf (M.field σ r n%"instance count"), first := ← naturalOf (M.field σ r n%"first")
    baseVertex := ← Web.Gpu.integerOf (M.field σ r n%"baseVertex"), firstInstance := ← naturalOf (M.field σ r n%"first instance"), isIndexed := ← flagOf (M.field σ r n%"is indexed") }

/-- The rectangles of a pass. -/
def viewportOf (σ : M.Store) (r : Ref) : Option Viewport := do
  let get (n : Ecma.Name) := numberOf (M.field σ r n)
  return { x := ← get n%"x", y := ← get n%"y", width := ← get n%"width", height := ← get n%"height", minDepth := ← get n%"minDepth", maxDepth := ← get n%"maxDepth" }

def scissorOf (σ : M.Store) (r : Ref) : Option ((Int × Int) × (Int × Int)) := do
  let get (n : Ecma.Name) := Web.Gpu.integerOf (M.field σ r n)
  let x ← get n%"x"
  let y ← get n%"y"
  return ((x, y), (x + (← get n%"width"), y + (← get n%"height")))

/-- The steps of a draw: how many samples passed all tests, and the store with what it left. -/
def runDraw (σ : M.Store) (job : Ref) : Except String (Nat × M.Store) := do
  let vertex ← shaderStageOf σ (M.field σ job n%"vertex")
  let fragment ← match M.field σ job n%"fragment" with
    | .record r => some <$> shaderStageOf σ (.record r)
    | _ => pure none
  let descriptor ← need "a pipeline" (recordOf (M.field σ job n%"descriptor"))
  let pipeline ← pipelineOf σ descriptor vertex fragment
  let bound ← (← need "bindings" (itemsOf σ (M.field σ job n%"bindings"))).mapM (boundOf σ)
  let immediates ← need "immediate data" ((itemsOf σ (M.field σ job n%"immediates")).bind (·.mapM naturalOf))
  let vertexBuffers ← (← need "vertex buffers" (itemsOf σ (M.field σ job n%"vertex buffers"))).mapM (vertexBufferOf σ)
  let indexBuffer ← match M.field σ job n%"index buffer" with
    | .record r => some <$> indexBufferOf σ r
    | _ => pure none
  let state : RenderState := {
    viewport := ← need "a viewport" ((recordOf (M.field σ job n%"viewport")).bind (viewportOf σ)), scissor := ← need "a scissor rectangle" ((recordOf (M.field σ job n%"scissor")).bind (scissorOf σ))
    blendConstant := ← need "a blend constant" ((itemsOf σ (M.field σ job n%"blend constant")).bind (·.mapM numberOf))
    stencilReference := ← need "a stencil reference" (naturalOf (M.field σ job n%"stencil reference")), indexBuffer, vertexBuffers, bindings := bindingsOf bound, immediates := bufferOf immediates }
  let call ← need "a draw call" ((recordOf (M.field σ job n%"call")).bind (drawCallOf σ))
  let colors ← (← need "color attachments" (itemsOf σ (M.field σ job n%"colors"))).mapM (attachmentOf σ pipeline.samples)
  let depth ← attachmentOf σ pipeline.samples (M.field σ job n%"depth")
  let stencil ← attachmentOf σ pipeline.samples (M.field σ job n%"stencil")
  let attachments : Attachments := { colors := colors.map (·.map (·.attachment)), depthStencil := { depth := depth.map (·.attachment), stencil := stencil.map (·.attachment) } }
  let out := draw pipeline state call attachments
  if let some what := out.stopped then throw what
  let σ ← (colors.zip out.attachments.colors).foldlM (init := σ) fun σ (before, after) => putBack before after σ
  let σ ← putBack depth out.attachments.depthStencil.depth σ
  let σ ← putBack stencil out.attachments.depthStencil.stencil σ
  return (out.attachments.passed.1.toNat, ← storeBindings (vertex :: fragment.toList) bound out.bindings σ)

/-- The most vertices of all its instances that a draw computes here: a program can ask for 4,294,967,295 of each. -/
def mostVertices : Nat := 2 ^ 24

/-- Whether a draw asks for more. -/
def hasTooManyVertices (σ : M.Store) (job : Ref) : Bool :=
  ((recordOf (M.field σ job n%"call")).bind (drawCallOf σ)).any fun call => mostVertices < call.count * call.instanceCount

/-- `TheSamplesThatADrawPasses ( job )`: draw, and tell how many samples passed all tests. -/
def theSamplesThatADrawPasses (job : Ref) : StoreOp M := fun σ => if hasTooManyVertices σ job then .stop (.limit n%"vertices of a draw") else match runDraw σ job with
  | .ok (passed, σ) => .value (ofNat passed) σ ()
  | .error what => .stop (.unsupported (Ecma.Name.ofString what))

/-- The steps of a dispatch. -/
def runWorkgroups (σ : M.Store) (job : Ref) : Except String M.Store := do
  let stage ← shaderStageOf σ (M.field σ job n%"compute")
  let bound ← (← need "bindings" (itemsOf σ (M.field σ job n%"bindings"))).mapM (boundOf σ)
  let immediates ← need "immediate data" ((itemsOf σ (M.field σ job n%"immediates")).bind (·.mapM naturalOf))
  let some [x, y, z] := (itemsOf σ (M.field σ job n%"count")).bind (·.mapM naturalOf) | throw "a count of workgroups"
  let bindings := bindingsOf bound
  let (buffers, handles) := resourcesOf stage bindings (bufferOf immediates)
  let out := dispatch stage (x, y, z) buffers {} handles
  if let some what := out.stopped then throw what
  storeBindings [stage] bound (bindings.after stage out) σ

/-- `RunTheWorkgroups ( job )`: “execute exactly one invocation of the entry point for each point in the compute shader grid” (WGSL §15.3). -/
def runTheWorkgroups (job : Ref) : StoreOp M := fun σ => match runWorkgroups σ job with
  | .ok σ => .value (.enum n%"unused") σ ()
  | .error what => .stop (.unsupported (Ecma.Name.ofString what))

/-- The operations of WebGPU that run a shader, by their names and arguments. -/
def drawOps : StoreOps M
  | alg, [.record job] => storeOps.find alg [(n%"TheSamplesThatADrawPasses", theSamplesThatADrawPasses job), (n%"RunTheWorkgroups", runTheWorkgroups job)]
  | _, _ => none

/-- All operations of WebGPU on the store. -/
def gpuOps : StoreOps M := fun alg args => (((storeOps alg args).or (texelOps alg args)).or (memoryOps alg args)).or (drawOps alg args)

end Web.Gpu
