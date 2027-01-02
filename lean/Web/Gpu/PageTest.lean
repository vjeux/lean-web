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

/-- spec 026 FR9: a pass writes the time when it begins and when it ends into two queries, a render pass and a compute pass (WebGPU §13.3, §16.1.4, §17.1.2, §20.4), in steps of 100 microseconds, and the second is of the
pass's last command. The page's clock says 1,234,567 and then 7,654,321 nanoseconds. -/
def passes_write_their_times : Bool :=
  let stamped (isRender : Bool) : String :=
    let writes (dictionary : String) : String × J := ("timestampWrites", .m dictionary [("querySet", .x "set"), ("beginningOfPassWriteIndex", 0), ("endOfPassWriteIndex", 1)])
    let color : J := .m "GPURenderPassColorAttachment" [("view", .x "view"), ("loadOp", "clear"), ("storeOp", "store"), ("clearValue", .xs [.d 0, .d 0, .d 1, .d 1])]
    answer ([.call "p" "GPU.requestAdapter" "gpu" [.m "GPURequestAdapterOptions" []], .await "adapter" "p",
      .call "q" "GPUAdapter.requestDevice" "adapter" [.m "GPUDeviceDescriptor" [("requiredFeatures", .xs ["timestamp-query"])]], .await "device" "q", .slot "queue" "device" "queue",
      .call "set" "GPUDevice.createQuerySet" "device" [.m "GPUQuerySetDescriptor" [("type", "timestamp"), ("count", 2)]],
      .call "times" "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", 16), ("usage", 516)]],
      .call "texture" "GPUDevice.createTexture" "device" [.m "GPUTextureDescriptor" [("size", .xs [1, 1]), ("format", "rgba8unorm"), ("usage", 17)]],
      .call "view" "GPUTexture.createView" "texture" [.m "GPUTextureViewDescriptor" []], encoder] ++
      (if isRender then [.call "pass" "GPUCommandEncoder.beginRenderPass" "encoder" [.m "GPURenderPassDescriptor" [("colorAttachments", .xs [color]), writes "GPURenderPassTimestampWrites"]],
        .call "_" "GPURenderPassEncoder.end" "pass"]
      else [.call "pass" "GPUCommandEncoder.beginComputePass" "encoder" [.m "GPUComputePassDescriptor" [writes "GPUComputePassTimestampWrites"]], .call "_" "GPUComputePassEncoder.end" "pass"]) ++
      .call "_" "GPUCommandEncoder.resolveQuerySet" "encoder" [.x "set", 0, 2, .x "times", 0] :: submit ++ ofBuffer "times" 16) ["read"] [1234567, 7654321]
  -- 1,200,000 and 7,600,000, each in 8 bytes, the lowest one first.
  let both := "[[128,79,18,0,0,0,0,0,128,247,115,0,0,0,0,0]]"
  stamped true == both ∧ stamped false == both

#guard passes_write_their_times

/-- spec 026 FR8, FR11: what is required is asked of what a page has made, and an error scope has the first error: a buffer without a usage and one of a size over the limit (WebGPU §5.1.3), a copy of a texture of another
device's and one of a stencil that the format has not (§13.5, docs/spec-issues/webgpu-names.md, rows 46 and 49), a dispatch of a shader whose binding only fragments see (row 55), and two entries for one binding (row 71).
The same lines with nothing wrong in them give no error. -/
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
  let group (bindings : List Nat) : List Line := [.call "both" "GPUDevice.createBindGroupLayout" "device" [.m "GPUBindGroupLayoutDescriptor" [("entries", .xs ([0, 1].map fun (n : Nat) =>
      .m "GPUBindGroupLayoutEntry" [("binding", n), ("visibility", 4), ("buffer", .m "GPUBufferBindingLayout" [])]))]],
    .call "uniform" "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", 16), ("usage", 64)]],
    .call "_" "GPUDevice.createBindGroup" "device" [.m "GPUBindGroupDescriptor" [("layout", .x "both"), ("entries", .xs (bindings.map fun (n : Nat) =>
      .m "GPUBindGroupEntry" [("binding", n), ("resource", .m "GPUBufferBinding" [("buffer", .x "uniform")])]))]]]
  let other : List Line := [.call "p" "GPU.requestAdapter" "gpu" [.m "GPURequestAdapterOptions" []], .await "adapter" "p",
    .call "q" "GPUAdapter.requestDevice" "adapter" [.m "GPUDeviceDescriptor" []], .await "other" "q"]
  let cases : List (List Line × Bool) := [(buffer 4 4, true), (buffer 4 0, false), (buffer 268435456 4, true), (buffer 268435460 4, false), (copy "device" "rgba8unorm" "all", true),
    (copy "other" "rgba8unorm" "all", false), (copy "device" "depth24plus-stencil8" "all", true), (copy "device" "depth16unorm" "stencil-only", false), (pipeline 4, true), (pipeline 2, false), (group [0, 1], true), (group [1, 1], false)]
  let names := (List.range cases.length).map (s!"e{·}")
  answer (device ++ other ++ (cases.zip names).flatMap fun ((lines, _), name) => withScope name lines) names ==
    "[" ++ String.intercalate "," (cases.map fun (_, isFine) => if isFine then "null" else "\"GPUValidationError\"") ++ "]"

#guard requirements_make_errors

/-- spec 026 FR9: a pass that is asked for while another one is open makes an error at its end, but for an encoder that was used before in that state (WebGPU §13.1, §16.1.3, docs/spec-issues/webgpu-names.md, row 72):
there its first end does nothing, and its second one is an error. So it is where an invalid buffer was used before. -/
def passes_that_never_began_end : Bool :=
  let pass (name : String) : Line := .call name "GPUCommandEncoder.beginComputePass" "encoder" [.m "GPUComputePassDescriptor" []]
  let clear : Line := .call "_" "GPUCommandEncoder.clearBuffer" "encoder" [.x "x", 0]
  let ends (name : String) : Line := .call "_" "GPUComputePassEncoder.end" name []
  let start : List Line := [.call "x" "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", 8), ("usage", 8)]], encoder, pass "first"]
  let ended (to : String) (lines : List Line) : List Line := start ++ lines ++ withScope to [ends "second"]
  let invalid : List Line := withScope "_" [.call "x" "GPUDevice.createBuffer" "device" [.m "GPUBufferDescriptor" [("size", 8), ("usage", 15)]]] ++ [encoder, clear, pass "first", pass "second"] ++
    withScope "d" [ends "second"]
  answer (device ++ ended "a" [pass "second"] ++ ended "b" [clear, pass "second"] ++ withScope "c" [ends "second"] ++ invalid) ["a", "b", "c", "d"] ==
    "[\"GPUValidationError\",null,\"GPUValidationError\",null]"

#guard passes_that_never_began_end

def texture (name format : String) (size : List J) (usage : Nat) (more : List (String × J) := []) : Line :=
  .call name "GPUDevice.createTexture" "device" [.m "GPUTextureDescriptor" (("size", J.xs size) :: ("format", J.s format) :: ("usage", J.n usage) :: more)]

/-- The first bytes of a texture. -/
def ofTexture (name : String) (count : Nat) : List Line := reading 256 [("read", 0, count)] (.call "_" "GPUCommandEncoder.copyTextureToBuffer" "encoder" [.m "GPUTexelCopyTextureInfo" [("texture", .x name)],
  .m "GPUTexelCopyBufferInfo" [("buffer", .x "back"), ("bytesPerRow", 256)], .xs [1, 1]])

/-- spec 026 FR9: a pass clears in the format of its view, of a slice of a texture with three dimensions as of one with two: half of the light is 188 of 255 in sRGB (WebGPU §17.1.1, §23.2.7). -/
def views_clear_in_their_format : Bool :=
  let cleared (dimension : String) (more : List (String × J)) : String := answer (device ++ [
    texture "t" "rgba8unorm" [1, 1, 1] 17 [("dimension", dimension), ("viewFormats", .xs ["rgba8unorm-srgb"])],
    .call "view" "GPUTexture.createView" "t" [.m "GPUTextureViewDescriptor" [("format", "rgba8unorm-srgb")]], encoder,
    .call "pass" "GPUCommandEncoder.beginRenderPass" "encoder" [.m "GPURenderPassDescriptor" [("colorAttachments", .xs [.m "GPURenderPassColorAttachment"
      (("view", J.x "view") :: ("loadOp", J.s "clear") :: ("storeOp", J.s "store") :: ("clearValue", J.xs [.d 1 1, .d 0, .d 1, .d 1 1]) :: more)])]],
    .call "_" "GPURenderPassEncoder.end" "pass"] ++ submit ++ ofTexture "t" 4) ["read"]
  cleared "2d" [] == "[[188,0,255,128]]" ∧ cleared "3d" [("depthSlice", 0)] == "[[188,0,255,128]]"

#guard views_clear_in_their_format

/-- spec 026 FR8: a component of a clear color that the format's type has not is the nearest one that it has (WebGPU §24.2, docs/spec-issues/webgpu-names.md, row 73): without its fraction, and no less and no more than
what the type has. Before that a page got an error for it. -/
def clear_colors_are_held_to_their_type : Bool :=
  let cleared (format : String) (size : Nat) (color : List J) : String := answer (device ++ [texture "t" format [1, 1] 17, encoder,
    .call "pass" "GPUCommandEncoder.beginRenderPass" "encoder" [.m "GPURenderPassDescriptor" [("colorAttachments", .xs [.m "GPURenderPassColorAttachment"
      [("view", .x "t"), ("loadOp", "clear"), ("storeOp", "store"), ("clearValue", .xs color)]])]],
    .call "_" "GPURenderPassEncoder.end" "pass"] ++ submit ++ ofTexture "t" size) ["read"]
  cleared "rgba8uint" 4 [.d (-1) 1, .d (-1), .d 7 2, .d 300] == "[[0,0,1,255]]" ∧ cleared "rg32sint" 8 [.d 2147483648, .d (-2147483649), .d 0, .d 0] == "[[255,255,255,127,0,0,0,128]]"

#guard clear_colors_are_held_to_their_type

/-- spec 026 FR12: a pixel of a canvas goes into a texture without its alpha, divided by it, or as it is (WebGPU §19.2). It is that of `rgba(200, 100, 50, 0.3)`: 60 of 77 is 198.7 of 255, which is 199 here and in
Chromium, and 198 in Firefox. The same in linear light for a texture of sRGB, whose bytes are the same again. -/
def pixels_are_divided_by_their_alpha : Bool :=
  let copied (format : String) (more : List (String × J)) : String := answer (device ++ [.picture "canvas" "OffscreenCanvas" 1 1 [60, 30, 15, 77], texture "t" format [1, 1] 19,
    .call "_" "GPUQueue.copyExternalImageToTexture" "queue" [.m "GPUCopyExternalImageSourceInfo" [("source", .x "canvas")], .m "GPUCopyExternalImageDestInfo" (("texture", .x "t") :: more), .xs [1, 1]]] ++
    ofTexture "t" 4) ["read"]
  copied "rgba8unorm" [] == "[[199,99,50,77]]" ∧ copied "rgba8unorm" [("premultipliedAlpha", true)] == "[[60,30,15,77]]" ∧ copied "rgba8unorm-srgb" [] == "[[199,99,50,77]]"

#guard pixels_are_divided_by_their_alpha

/-- spec 026 FR9, FR12: the contents of a frame are imported without the premultiplied alpha, and the texture knows its device (WebGPU §6.4.1). -/
def frames_are_imported : Bool :=
  answer (device ++ [.picture "frame" "VideoFrame" 1 1 [60, 30, 15, 77], .call "external" "GPUDevice.importExternalTexture" "device" [.m "GPUExternalTextureDescriptor" [("source", .x "frame"), ("label", "of a frame")]],
    .slot "label" "external" "label", .slot "expired" "external" "expired"]) ["external", "label", "expired"] == "[\"GPUExternalTexture\",\"of a frame\",false]"

#guard frames_are_imported

/-- spec 026 FR12: a frame has the size in which it is shown, and not that of its pixels (WebGPU §11.2.5). In its own size it is copied pixel by pixel, more than that is an error, and in another size its picture is scaled first, by
HTML's steps: from two pixels to four, those between are a quarter of the way from each, and to one, it is half way. An external texture has the descriptor with which it was made (§6.4). -/
def frames_have_the_size_in_which_they_are_shown : Bool :=
  let copied (shown size : Nat) : String := answer (device ++ [.picture "frame" "VideoFrame" 2 1 [60, 30, 15, 255, 10, 20, 30, 255], .put "frame" "display width" shown, texture "t" "rgba8unorm" [4, 1] 19,
    .call "said" "GPUQueue.copyExternalImageToTexture" "queue" [.m "GPUCopyExternalImageSourceInfo" [("source", .x "frame"), ("origin", .xs [J.n (size - 1 : Nat), 0])], .m "GPUCopyExternalImageDestInfo" [("texture", .x "t")], .xs [1, 1]]] ++
    ofTexture "t" 4) ["said", "read"]
  copied 2 2 == "[\"~unused~\",[10,20,30,255]]" ∧ copied 2 3 == "[\"OperationError\",[0,0,0,0]]" ∧ copied 1 2 == "[\"OperationError\",[0,0,0,0]]" ∧
  copied 4 2 == "[\"~unused~\",[48,28,19,255]]" ∧ copied 4 3 == "[\"~unused~\",[23,23,26,255]]" ∧ copied 4 4 == "[\"~unused~\",[10,20,30,255]]" ∧ copied 1 1 == "[\"~unused~\",[35,25,23,255]]" ∧
  answer (device ++ [.picture "frame" "VideoFrame" 1 1 [60, 30, 15, 77], .call "external" "GPUDevice.importExternalTexture" "device" [.m "GPUExternalTextureDescriptor" [("source", .x "frame"), ("label", "of a frame")]],
    .slot "descriptor" "external" "descriptor", .call "label" "MapGet" "descriptor" ["label"], .call "source" "MapGet" "descriptor" ["source"]]) ["label", "source"] == "[\"of a frame\",\"VideoFrame\"]"

#guard frames_have_the_size_in_which_they_are_shown

/-- spec 026 FR12: a canvas has a texture of its size, a canvas element too, whose size is in its attributes. When the device ends, and with a usage of 0, the texture is an invalid one, and the canvas goes on: the next one is
as wide as the canvas is then (WebGPU §21.2, §21.4). -/
def canvases_have_textures : Bool :=
  let script (interface : String) (usage : Nat) (ends : List Line) : String := answer (device ++ [.picture "canvas" interface 2 5 [], .call "context" "CreateAWebgpuContextOnACanvas" "canvas",
    .call "_" "GPUCanvasContext.configure" "context" [.m "GPUCanvasConfiguration" [("device", .x "device"), ("format", "rgba8unorm"), ("usage", usage)]], .call "first" "GPUCanvasContext.getCurrentTexture" "context"] ++ ends ++ [
    .call "_" "UpdatingTheRenderingOfAWebGPUCanvas" "context", .call "second" "GPUCanvasContext.getCurrentTexture" "context", .slot "width" "second" "width", .slot "height" "second" "height"])
    ["first", "second", "width", "height"]
  let isRight (answer : String) : Bool := answer == "[\"GPUTexture\",\"GPUTexture\",2,5]"
  isRight (script "OffscreenCanvas" 16 []) ∧ isRight (script "HTMLCanvasElement" 16 []) ∧ isRight (script "OffscreenCanvas" 0 []) ∧ isRight (script "OffscreenCanvas" 16 [.call "_" "GPUDevice.destroy" "device"])

#guard canvases_have_textures

end Web.Gpu.Page
