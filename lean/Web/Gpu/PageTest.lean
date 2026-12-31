import Web.Gpu.Page

/-!
# WebGPU's steps, run

Scripts for the page of `Web.Gpu.Page`: each line is a method of WebGPU with its arguments, whose steps are those of the text (`spec-data/webgpu/20261116`). Chromium 159.0.8154.112 and Firefox 162.0.2 give the same for
the same calls in JavaScript, each byte and each error, run with WebGPU on SwiftShader on Dec 31 2026.
-/

namespace Web.Gpu.Page

/-- `const adapter = await navigator.gpu.requestAdapter(); const device = await adapter.requestDevice(); const queue = device.queue;` -/
def device : List Line := [
  .call "p" "GPU.requestAdapter" "gpu" [.m "GPURequestAdapterOptions" []], .await "adapter" "p",
  .call "q" "GPUAdapter.requestDevice" "adapter" [.m "GPUDeviceDescriptor" []], .await "device" "q", .slot "queue" "device" "queue"]

def encoder : Line := .call "encoder" "GPUDevice.createCommandEncoder" "device" [.m "GPUCommandEncoderDescriptor" []]

def submit : List Line := [.call "commands" "GPUCommandEncoder.finish" "encoder" [.m "GPUCommandBufferDescriptor" []], .call "_" "GPUQueue.submit" "queue" [.xs [.x "commands"]]]

/-- `const back = device.createBuffer({ size, usage: COPY_DST | MAP_READ });` with what `copy` writes into it, and some of its ranges by their names when it is mapped: where each begins, and how many bytes it has. -/
def reading (size : Nat) (ranges : List (String × Nat × Nat)) (copy : Line) : List Line :=
  .call "back" "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", size), ("usage", 9)]] :: encoder :: copy :: submit ++
    [.call "mapped" "GPUBuffer.mapAsync" "back" [1, 0], .await "_" "mapped"] ++ ranges.map fun (name, offset, count) => .call name "GPUBuffer.getMappedRange" "back" [offset, count]

def ofBuffer (name : String) (size : Nat) : List Line := reading size [("read", 0, size)] (.call "_" "GPUCommandEncoder.copyBufferToBufferAtOffsets" "encoder" [.x name, 0, .x "back", 0, size])

def shader (name code : String) : Line := .call name "GPUDevice.createShaderModule" "device" [.m "GPUShaderModuleDescriptor" [("code", code)]]

/-- The first error that some lines have made, or `null`. -/
def withScope (to : String) (lines : List Line) : List Line :=
  .call "_" "GPUDevice.pushErrorScope" "device" ["validation"] :: lines ++ [.call "scope" "GPUDevice.popErrorScope" "device", .await to "scope"]

/-- spec 026 FR7, FR8: a device from an adapter, which gives one only; what is written into a mapped buffer is what a copy of it reads, and an unmapped one has no range (WebGPU §4.3, §5.2, §13.4). -/
def buffers_are_mapped_and_copied : Bool :=
  answer (device ++ [.call "again" "GPUAdapter.requestDevice" "adapter" [.m "GPUDeviceDescriptor" []], .await "second" "again",
    .call "a" "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", 8), ("usage", 4), ("mappedAtCreation", true)]],
    .call "range" "GPUBuffer.getMappedRange" "a" [0], .store "range" 0 [1, 2, 3, 4], .call "_" "GPUBuffer.unmap" "a", .call "late" "GPUBuffer.getMappedRange" "a" [0]] ++ ofBuffer "a" 8)
    ["adapter", "device", "queue", "second", "range", "late", "read"] ==
  "[\"GPUAdapter\",\"GPUDevice\",\"GPUQueue\",\"OperationError\",\"detached\",\"OperationError\",[1,2,3,4,0,0,0,0]]"

#guard buffers_are_mapped_and_copied

/-- spec 026 FR8: the end of a device takes the ranges of all its buffers, also of one that is invalid, for it has a usage of 0, and was mapped all the same (WebGPU §4.4, §5.1.3). A range without a byte is refused inside
of another one and not on its border (§5.2; docs/open-points.md). -/
def ranges_end_and_do_not_overlap : Bool :=
  let mapped (name : String) (size usage : Nat) : Line := .call name "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", size), ("usage", usage), ("mappedAtCreation", true)]]
  let range (name buffer : String) (offset size : Nat) : Line := .call name "GPUBuffer.getMappedRange" buffer [offset, size]
  answer (device ++ [mapped "a" 8 0, mapped "b" 8 4, range "ofA" "a" 0 8, range "ofB" "b" 0 8, .call "_" "GPUDevice.destroy" "device"]) ["ofA", "ofB"] == "[\"detached\",\"detached\"]" ∧
  answer (device ++ [mapped "a" 32 4, range "x" "a" 0 16, range "inside" "a" 8 0, range "first" "a" 0 0, range "behind" "a" 16 0, range "next" "a" 16 8]) ["inside", "first", "behind", "next"] ==
    "[\"OperationError\",[],[],[0,0,0,0,0,0,0,0]]"

#guard ranges_end_and_do_not_overlap

/-- spec 026 FR9: a dispatch runs its shader once for each workgroup, on the buffer that is bound (WebGPU §16.1.2, §23.1). -/
def dispatches_run_their_shader : Bool :=
  answer (device ++ [
    shader "module" "@group(0) @binding(0) var<storage, read_write> o : array<u32>; @compute @workgroup_size(2) fn main(@builtin(global_invocation_id) id : vec3u) { o[id.x] = id.x * 10 + 7; }",
    .call "pipeline" "GPUDevice.createComputePipeline" "device" [.m "GPUComputePipelineDescriptor" [("layout", "auto"), ("compute", .m "GPUProgrammableStage" [("module", .x "module")])]],
    .call "layout" "GPUPipelineBase.getBindGroupLayout" "pipeline" [0],
    .call "o" "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", 16), ("usage", 132)]],
    .call "group" "GPUDevice.createBindGroup" "device" [.m "GPUBindGroupDescriptor" [("layout", .x "layout"), ("entries", .xs [.m "GPUBindGroupEntry" [("binding", 0), ("resource", .x "o")]])]],
    encoder, .call "pass" "GPUCommandEncoder.beginComputePass" "encoder" [.m "GPUComputePassDescriptor" []], .call "_" "GPUComputePassEncoder.setPipeline" "pass" [.x "pipeline"],
    .call "_" "GPUBindingCommandsMixin.setBindGroup" "pass" [0, .x "group", .xs []], .call "_" "GPUComputePassEncoder.dispatchWorkgroups" "pass" [2, 1, 1],
    .call "_" "GPUComputePassEncoder.end" "pass"] ++ submit ++ ofBuffer "o" 16) ["read"] == "[[7,0,0,0,17,0,0,0,27,0,0,0,37,0,0,0]]"

#guard dispatches_run_their_shader

/-- spec 026 FR9: a pass clears its attachment, and a triangle covers the pixels whose middle it has: of 2 × 2 three, for the middle of the upper right one is outside of it. Its corners are behind the edges of the
viewport, which cut it off (WebGPU §17, §23.2). Half of 255 is rounded to 127 or to 128 (§26.1.1), and here it is the greater one. -/
def passes_draw_triangles : Bool :=
  answer (device ++ [
    shader "module" "@vertex fn v(@builtin(vertex_index) i : u32) -> @builtin(position) vec4f { return vec4f(array(vec2f(-1, -1), vec2f(1.2, -1), vec2f(-1, 1.2))[i], 0, 1); }
@fragment fn f() -> @location(0) vec4f { return vec4f(1, 0.5, 0, 1); }",
    .call "pipeline" "GPUDevice.createRenderPipeline" "device" [.m "GPURenderPipelineDescriptor" [("layout", "auto"), ("vertex", .m "GPUVertexState" [("module", .x "module")]),
      ("fragment", .m "GPUFragmentState" [("module", .x "module"), ("targets", .xs [.m "GPUColorTargetState" [("format", "rgba8unorm")]])])]],
    .call "texture" "GPUDevice.createTexture" "device" [.m "GPUTextureDescriptor" [("size", .xs [2, 2]), ("format", "rgba8unorm"), ("usage", 17)]],
    .call "view" "GPUTexture.createView" "texture" [.m "GPUTextureViewDescriptor" []], encoder,
    .call "pass" "GPUCommandEncoder.beginRenderPass" "encoder" [.m "GPURenderPassDescriptor" [("colorAttachments", .xs [.m "GPURenderPassColorAttachment"
      [("view", .x "view"), ("loadOp", "clear"), ("storeOp", "store"), ("clearValue", .xs [.d 0, .d 0, .d 1, .d 1])]])]],
    .call "_" "GPURenderCommandsMixin.setPipeline" "pass" [.x "pipeline"], .call "_" "GPURenderCommandsMixin.draw" "pass" [3, 1, 0, 0], .call "_" "GPURenderPassEncoder.end" "pass"] ++ submit ++
    reading 264 [("top", 0, 8), ("bottom", 256, 8)] (.call "_" "GPUCommandEncoder.copyTextureToBuffer" "encoder" [.m "GPUTexelCopyTextureInfo" [("texture", .x "texture")],
      .m "GPUTexelCopyBufferInfo" [("buffer", .x "back"), ("bytesPerRow", 256)], .xs [2, 2]])) ["top", "bottom"] == "[[255,128,0,255,0,0,255,255],[255,128,0,255,255,128,0,255]]"

#guard passes_draw_triangles

/-- spec 026 FR8, FR11: what is required is asked of what a page has made, and an error scope has the first error: a buffer without a usage and one of a size over the limit (WebGPU §5.1.3), a copy of a texture of another
device's and one of a stencil that the format has not (§13.5, docs/spec-issues/webgpu-names.md, rows 46 and 49), and a dispatch of a shader whose binding only fragments see (row 55). The same lines with nothing wrong in
them give no error. -/
def requirements_make_errors : Bool :=
  let buffer (size usage : Nat) : List Line := [.call "x" "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", size), ("usage", usage)]]]
  let texture (name on format : String) : Line := .call name "GPUDevice.createTexture" on [.m "GPUTextureDescriptor" [("size", .xs [1, 1]), ("format", format), ("usage", 3)]]
  let copy (on format aspect : String) : List Line :=
    let of (name : String) : J := .m "GPUTexelCopyTextureInfo" [("texture", .x name), ("aspect", aspect)]
    [texture "from" on format, texture "to" "device" format, encoder, .call "_" "GPUCommandEncoder.copyTextureToTexture" "encoder" [of "from", of "to", .xs [1, 1]],
      .call "_" "GPUCommandEncoder.finish" "encoder" [.m "GPUCommandBufferDescriptor" []]]
  let pipeline (visibility : Nat) : List Line := [shader "module" "@group(0) @binding(0) var<uniform> u : vec4f; @compute @workgroup_size(1) fn main() { _ = u; }",
    .call "layout" "GPUDevice.createBindGroupLayout" "device" [.m "GPUBindGroupLayoutDescriptor" [("entries", .xs [.m "GPUBindGroupLayoutEntry"
      [("binding", 0), ("visibility", visibility), ("buffer", .m "GPUBufferBindingLayout" [])]])]],
    .call "all" "GPUDevice.createPipelineLayout" "device" [.m "GPUPipelineLayoutDescriptor" [("bindGroupLayouts", .xs [.x "layout"])]],
    .call "_" "GPUDevice.createComputePipeline" "device" [.m "GPUComputePipelineDescriptor" [("layout", .x "all"), ("compute", .m "GPUProgrammableStage" [("module", .x "module")])]]]
  let other : List Line := [.call "p" "GPU.requestAdapter" "gpu" [.m "GPURequestAdapterOptions" []], .await "adapter" "p",
    .call "q" "GPUAdapter.requestDevice" "adapter" [.m "GPUDeviceDescriptor" []], .await "other" "q"]
  let cases : List (List Line × Bool) := [(buffer 4 4, true), (buffer 4 0, false), (buffer 268435456 4, true), (buffer 268435460 4, false), (copy "device" "rgba8unorm" "all", true),
    (copy "other" "rgba8unorm" "all", false), (copy "device" "depth24plus-stencil8" "all", true), (copy "device" "depth16unorm" "stencil-only", false), (pipeline 4, true), (pipeline 2, false)]
  let names := (List.range cases.length).map (s!"e{·}")
  answer (device ++ other ++ (cases.zip names).flatMap fun ((lines, _), name) => withScope name lines) names ==
    "[" ++ String.intercalate "," (cases.map fun (_, isFine) => if isFine then "null" else "\"GPUValidationError\"") ++ "]"

#guard requirements_make_errors

end Web.Gpu.Page
