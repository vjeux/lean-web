import Shaders.Render.Decision
import Shaders.Wgsl.Run.Dispatch

/-!
# From a draw to primitives

WebGPU §23.2.1 to §23.2.3: which vertices a draw has, what the vertex shader is given for each and makes of it, and which of them are a point, a line or a triangle together.
-/

namespace Shaders.Render

open Raster.Real Shaders.Wgsl

/-! ## Indices (§23.2.1) -/

/-- §10.3.7: “The index format determines both the data type of index values in a buffer and, when used with strip primitive topologies ("line-strip" or "triangle-strip") also specifies the primitive restart
value. The primitive restart value indicates which index value indicates that a new primitive should be started rather than continuing to construct the triangle strip with the prior indexed vertices.” -/
inductive IndexFormat where
  | uint16
  | uint32
deriving DecidableEq, Repr, Inhabited

/-- “Byte size” -/
def IndexFormat.bytes : IndexFormat → Nat
  | .uint16 => 2
  | .uint32 => 4

/-- “Primitive restart value” -/
def IndexFormat.restart : IndexFormat → Nat
  | .uint16 => 0xFFFF
  | .uint32 => 0xFFFFFFFF

/-- The index buffer that is set: where it begins in its buffer, and how many bytes it has. -/
structure IndexBuffer where
  contents : Buffer
  format : IndexFormat
  offset : Nat := 0
  size : Nat
deriving Inhabited

/-- “drawCall: The draw call parameters. May come from function arguments or an INDIRECT buffer.” -/
structure DrawCall where
  /-- `vertexCount`, or `indexCount`. -/
  count : Nat
  instanceCount : Nat := 1
  /-- `firstVertex`, or `firstIndex`. -/
  first : Nat := 0
  baseVertex : Int := 0
  firstInstance : Nat := 0
  isIndexed : Bool := false
deriving Repr, Inhabited

/-- `fetch index`: “Interpret the data in state.[[index_buffer]], starting at offset state.[[index_buffer_offset]] + i × indexSize, of size indexSize bytes, as an unsigned integer and return it.” Behind the
end it is “out of bounds”. Reading (`docs/spec-issues/webgpu-rasterization.md`): the size is that of the part of the buffer that is set, so the offset is no part of the sum that the text compares with it. -/
def fetchIndex (i : Nat) (b : IndexBuffer) : Option Nat :=
  let at_ := (b.offset + i * b.format.bytes) / 2
  if (i + 1) * b.format.bytes > b.size then none
  else some (match b.format with
    | .uint16 => (b.contents.bitsAt at_).value
    | .uint32 => (b.contents.bitsAt at_).value + 2 ^ 16 * (b.contents.bitsAt (at_ + 1)).value)

/-- `resolve indices`: “At the first stage of rendering, the pipeline builds a list of vertices to process for each instance.” A draw whose indices are not all there has none: “If relativeVertexIndex has the
special value "out of bounds", return the empty list.” The list is split where `strip` says so (§23.2.3): “the vertexIndexList is split into sub-lists using the maximum value of desc.stripIndexFormat as a
separator.” Reading (the same page): that is asked of the numbers in the buffer, before `baseVertex` is added to them. And what shaders get is a `u32` (WGSL §13.3.1.1.14), so the number behind 4,294,967,295 is 0. -/
def resolveIndices (call : DrawCall) (buffer : Option IndexBuffer) (strip : Option IndexFormat) : List (List Nat) :=
  if call.isIndexed then
    match buffer.bind fun b => (List.range call.count).mapM fun i => fetchIndex (i + call.first) b with
    | none => []
    | some all =>
      let isEnd (n : Nat) : Bool := strip.any (·.restart = n)
      let lists := all.foldr (init := [[]]) fun n (lists : List (List Nat)) => match lists with
        | first :: rest => if isEnd n then [] :: first :: rest else (n :: first) :: rest
        | [] => [[n]]
      lists.map fun list => list.map fun (n : Nat) => ((call.baseVertex + n) % 2 ^ 32).toNat
  else [(List.range call.count).map fun i => (call.first + i) % 2 ^ 32]

/-- The number that a shader gets for an instance of a draw, a `u32` like that of a vertex. -/
def DrawCall.instance (call : DrawCall) (i : Nat) : Nat := (call.firstInstance + i) % 2 ^ 32

/-! ## Primitives (§23.2.3) -/

/-- §10.3.2: “GPUPrimitiveTopology defines the primitive type draw calls made with a GPURenderPipeline will use.” -/
inductive Topology where
  | pointList
  | lineList
  | lineStrip
  | triangleList
  | triangleStrip
deriving DecidableEq, Repr, Inhabited

def Topology.isStrip (t : Topology) : Bool := t = .lineStrip ∨ t = .triangleStrip

/-- `assemble primitives`: the vertices of each primitive, from a list of them. “Any incomplete primitives are dropped.” -/
def assemble {α : Type} (t : Topology) (vl : List α) : List (List α) :=
  let a := vl.toArray
  let pick (indices : List Nat) : Option (List α) := indices.mapM (a[·]?)
  match t with
  -- “Each vertex defines a point primitive.”
  | .pointList => vl.map ([·])
  -- “Line primitives are composed from (vl.0, vl.1), then (vl.2, vl.3), then (vl.4 to vl.5), etc. Each subsequent primitive takes 2 vertices.”
  | .lineList => (List.range (a.size / 2)).filterMap fun i => pick [2 * i, 2 * i + 1]
  -- “Line primitives are composed from (vl.0, vl.1), then (vl.1, vl.2), then (vl.2, vl.3), etc. Each subsequent primitive takes 1 vertex.”
  | .lineStrip => (List.range (a.size - 1)).filterMap fun i => pick [i, i + 1]
  -- “Triangle primitives are composed from (vl.0, vl.1, vl.2), then (vl.3, vl.4, vl.5), then (vl.6, vl.7, vl.8), etc. Each subsequent primitive takes 3 vertices.”
  | .triangleList => (List.range (a.size / 3)).filterMap fun i => pick [3 * i, 3 * i + 1, 3 * i + 2]
  -- “Triangle primitives are composed from (vl.0, vl.1, vl.2), then (vl.2, vl.1, vl.3), then (vl.2, vl.3, vl.4), then (vl.4, vl.3, vl.5), etc. Each subsequent primitive takes 1 vertices.”
  | .triangleStrip => (List.range (a.size - 2)).filterMap fun i => pick (if i % 2 = 0 then [i, i + 1, i + 2] else [i + 1, i, i + 2])

/-! ## Attributes (§10.3.7, §23.2.2) -/

/-- §10.3.7.1: “The GPUVertexFormat of a vertex attribute indicates how data from a vertex buffer will be interpreted and exposed to the shader. The name of the format specifies the order of components, bits per
component, and vertex data type for the component.” So the name is read here: `unorm8x4` has four channels `8unorm`. -/
def vertexFormat? (name : String) : Option TexelFormatLayout :=
  let letters := ['r', 'g', 'b', 'a']
  let packed (isSigned : Bool) : TexelFormatLayout :=
    let channel (bits : Nat) : ChannelLayout := if isSigned then
        let most : Nat := 2 ^ (bits - 1) - 1
        { format := .«8snorm», bits, stored := .integer (-(most : Int) - 1) most, type := .f32, loaded := .over most, written := .within (-1) 1 }
      else
        let most : Nat := 2 ^ bits - 1
        { format := .«8unorm», bits, stored := .integer 0 most, type := .f32, loaded := .over most, written := .within 0 1 }
    { channels := [('r', 0, channel 10), ('g', 10, channel 10), ('b', 20, channel 10), ('a', 30, channel 2)], value := (.f32, letters.map .channel), bits := 32 }
  match name with
  | "unorm10-10-10-2" => some (packed false)
  | "snorm10-10-10-2" => some (packed true)
  | "unorm8x4-bgra" => some (.of (['b', 'g', 'r', 'a'].map (·, .«8unorm»)) (.f32, letters.map .channel))
  | _ =>
    let kind := name.toList.takeWhile (!·.isDigit)
    let (bits, count) := match (String.ofList (name.toList.drop kind.length)).splitOn "x" with
      | [bits, count] => (bits, count.toNat?.getD 0)
      | [bits] => (bits, 1)
      | _ => ("", 0)
    -- “"uint" unsigned int”, “"sint" signed int”, “"unorm" unsigned normalized”, “"snorm" signed normalized”, “"float" floating point”.
    (ChannelFormat.all.find? (·.name = bits ++ String.ofList kind)).bind fun format => (ChannelLayout.of? format).bind fun c =>
      if count = 0 ∨ count > 4 then none
      else
        let own := letters.take count
        some (.of (own.map (·, format)) (c.type, own.map .channel))

/-- §10.3.7: “Whether each element of this array represents per-vertex data or per-instance data”. -/
inductive StepMode where
  | vertex
  | «instance»
deriving DecidableEq, Repr, Inhabited

/-- “Each GPUVertexAttribute describes its format and its offset, in bytes, within the structure. Each attribute appears as a separate input in a vertex shader, each bound by a numeric location, which is
specified by shaderLocation.” -/
structure VertexAttribute where
  format : TexelFormatLayout
  offset : Nat
  location : Nat
deriving Inhabited

/-- “A vertex buffer is, conceptually, a view into buffer memory as an array of structures. arrayStride is the stride, in bytes, between elements of that array.” With what is bound to it: “the buffer, offset,
and size at slot i of state.[[vertex_buffers]].” -/
structure VertexBuffer where
  contents : Buffer
  offset : Nat := 0
  size : Nat
  stride : Nat
  stepMode : StepMode := .vertex
  attributes : List VertexAttribute
deriving Inhabited

/-- A channel of an attribute at a bit of a buffer. A scalar that a shader has written there keeps its bounds. -/
private def channelAt (b : Buffer) (c : ChannelLayout) (bit : Nat) : Approx :=
  let whole (s : Scalar) : Approx := b.scalar s (bit / 16)
  if c.format = .«32float» then whole .f32 else if c.format = .«32uint» then whole .u32 else if c.format = .«32sint» then whole .i32
  else if c.format = .«16float» then match whole .f16 with
    | .float v range _ => .float v range none
    | x => x
  else
    let cells := [b.bitsAt (bit / 16), b.bitsAt (bit / 16 + 1)]
    let n := (cells.map (·.value)).foldr (fun low rest => low + 2 ^ 16 * rest) 0
    let isKnown := (cells.take ((bit % 16 + c.bits + 15) / 16)).all fun f => f.within.all fun (low, high) => low = high
    let code := c.codeOf (n >>> (bit % 16) % 2 ^ c.bits)
    c.load (if isKnown then .point code else c.any code)

/-- “Adjust the data size to the shader type”: “if both are scalar, or both are vectors of the same dimensionality, no adjustment is needed. if data is vector but the shader type is scalar, then only the first
component is extracted. if both are vectors, and data has a higher dimension, the extra components are dropped.” “if the shader type is a vector of higher dimensionality, or the data is a scalar, then the
missing components are filled from vec4<*>(0, 0, 0, 1) value.” -/
def adjust (data : Scalar) (all : List Approx) (to : Ty) : Option Value :=
  let one : Approx := if data.isInteger then .ofInt 1 else .ofFloat 1
  let filled := all ++ ([.zero data, .zero data, .zero data, one] : List Approx).drop all.length
  let convert (s : Scalar) (x : Approx) : Option Approx := (convertScalar false data s x).toOption
  match to with
  | .scalar s => (filled.head?.bind (convert s)).map (.scalar s)
  | .vec (.is n) (.is s) => ((filled.take n).mapM (convert s)).map (.vec s)
  | _ => none

/-- Where a vertex buffer has an attribute of a vertex: “Let attributeOffset be vertexBufferOffset + vertexElementIndex * vertexBufferLayout.arrayStride + attributeDesc.offset.” -/
def VertexBuffer.place (b : VertexBuffer) (vertexIndex instanceIndex : Nat) (a : VertexAttribute) : Nat :=
  -- “"vertex": vertexIndex. "instance": instanceIndex.”
  let element := match b.stepMode with
    | .vertex => vertexIndex
    | .«instance» => instanceIndex
  b.offset + element * b.stride + a.offset

/-- “If attributeOffset + byteSize(attributeDesc.format) > vertexBufferOffset + vertexBufferBindingSize: Set drawCallOutOfBounds to true.” -/
def VertexBuffer.isOutside (b : VertexBuffer) (vertexIndex instanceIndex : Nat) : Bool :=
  b.attributes.any fun a => b.place vertexIndex instanceIndex a + a.format.bits / 8 > b.offset + b.size

/-- What a vertex buffer has for a vertex: each attribute at its location. -/
def attributesOf (b : VertexBuffer) (types : List (Nat × Ty)) (vertexIndex instanceIndex : Nat) : List (Nat × Value) :=
  let place := b.place vertexIndex instanceIndex
  let isOutside := b.isOutside vertexIndex instanceIndex
  b.attributes.filterMap fun a => (types.lookup a.location).bind fun type =>
    let data := a.format.channels.map fun (letter, first, c) => (letter, channelAt b.contents c (8 * place a + first))
    -- “The components are loaded in the order x, y, z, w from buffer memory.” Those of `unorm8x4-bgra` are not.
    let ordered := a.format.value.2.filterMap fun | .channel letter => data.lookup letter | .constant _ => none
    let v := adjust a.format.value.1 ordered type
    -- “Load the attribute data according to WGSL's invalid memory reference behavior, from vertexBuffer.” “Invalid memory reference allows several behaviors”.
    (if isOutside then v.map Value.unsure else v).map (a.location, ·)

/-! ## Vertices (§23.2.2) -/

/-- What a vertex shader gives for a vertex. -/
structure Vertex where
  /-- “Vertex shaders have to produce a built-in position (of type vec4<f32>), which denotes the clip position of a vertex in clip space coordinates.” (§23.2.4) -/
  position : List Approx
  clipDistances : List Approx := []
  /-- The user-defined outputs, by their locations. -/
  outputs : List (Nat × Value) := []
  /-- Whether the position has the attribute `invariant`. -/
  isInvariant : Bool := false
deriving Repr, Inhabited

/-- Whether two GPU runs have to give the same position for these two vertices. WGSL §12.10: “When applied to the position built-in output value of a vertex shader, the computation of the result is invariant across different programs and
different invocations of the same entry point. That is, if the data and control flow match for two position outputs in different entry points, then the result values are guaranteed to be the same. There is no effect on a position built-in
input value.” What was computed in the same way from the same data is the same number with the same bounds here. -/
def Vertex.isSamePosition (a b : Vertex) : Bool := a.isInvariant && b.isInvariant && a.position = b.position

/-- The outputs of an entry point, each with its attributes. -/
def outputsOf (stage : ShaderStage) (result : Value) : List (IoAttributes × Value) := match stage.entry.returns, result with
  | some (.struct name), .struct members => ((stage.types.structure? name).map (·.members)).getD [] |>.filterMap fun m => (members.lookup m.name).map (m.io, ·)
  | some _, v => [(stage.entry.returnIo, v)]
  | none, _ => []

/-- A vertex from the result of the shader. -/
def vertexOf (stage : ShaderStage) (result : Value) : Vertex :=
  let all := outputsOf stage result
  let numbers : Value → List Approx
    -- `clip_distances` is “array<f32, N>”.
    | .array elements => elements.flatMap fun v => v.scalars.map (·.2)
    | v => v.scalars.map (·.2)
  let builtin (b : BuiltinValue) : List Approx := ((all.find? (·.1.builtin = some b)).map fun (_, v) => numbers v).getD []
  { isInvariant := all.any fun (io, _) => io.builtin = some .position ∧ io.invariant, position := builtin .position, clipDistances := builtin .clip_distances, outputs := all.filterMap fun (io, v) => io.location.map (·, v) }

/-- `process vertices`: what the shader is given for a vertex. “Set the vertex_index builtin, if any, to vertexIndex. Set the instance_index builtin, if any, to instanceIndex.” For WGSL §13.3.1.1.14 the first is
the “Index of the current vertex within the current API-level draw command, independent of draw instancing. For a non-indexed draw, the first vertex has an index equal to the firstVertex argument of the draw,
whether provided directly or indirectly. The index is incremented by one for each additional vertex in the draw instance. For an indexed draw, the index is equal to the index buffer entry for the vertex, plus the
baseVertex argument of the draw, whether provided directly or indirectly.” And the second, by §13.3.1.1.6: “Instance index of the current vertex within the current API-level draw command. The first instance has an
index equal to the firstInstance argument of the draw, whether provided directly or indirectly. The index is incremented by one for each additional instance in the draw.” -/
def vertexInput (buffers : List VertexBuffer) (types : List (Nat × Ty)) (vertexIndex instanceIndex : Nat) : Input :=
  { builtins := [(.vertex_index, .scalar .u32 (.ofInt vertexIndex)), (.instance_index, .scalar .u32 (.ofInt instanceIndex))]
    located := buffers.flatMap fun b => attributesOf b types vertexIndex instanceIndex }

end Shaders.Render
