// The page that a browser has for the comparisons (`browser.rs`). A question has either modules of WGSL, each with the buffers that it reads if it is to be run, or blocks of compressed textures. All bytes are written in
// hexadecimal digits.

const bytesOf = (digits) => Uint8Array.from({ length: digits.length / 2 }, (_, i) => parseInt(digits.slice(2 * i, 2 * i + 2), 16));
const hex = (bytes) => Array.from(new Uint8Array(bytes), (byte) => byte.toString(16).padStart(2, "0")).join("");

let made;
/** The device, with every feature that the browser has, and every limit as it is. */
const device = () =>
  (made ??= (async () => {
    const adapter = await navigator.gpu.requestAdapter();
    const own = await adapter.requestDevice({ requiredFeatures: [...adapter.features] });
    // A device that is gone has no answers, and the next question gets a new one.
    own.lost.then(() => (made = undefined));
    return own;
  })());

/** What an operation gives, and what is wrong with it if something is. */
async function watched(gpu, operation) {
  gpu.pushErrorScope("internal");
  gpu.pushErrorScope("validation");
  const result = await operation();
  const [invalid, broken] = await Promise.all([gpu.popErrorScope(), gpu.popErrorScope()]);
  return { result, why: invalid?.message ?? broken?.message };
}

/** The bytes of a buffer. */
async function read(gpu, buffer) {
  const back = gpu.createBuffer({ size: buffer.size, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
  const encoder = gpu.createCommandEncoder();
  encoder.copyBufferToBuffer(buffer, 0, back, 0, buffer.size);
  gpu.queue.submit([encoder.finish()]);
  await back.mapAsync(GPUMapMode.READ);
  const bytes = back.getMappedRange().slice(0);
  back.destroy();
  return bytes;
}

/** Whether something is a module, and what it writes when it runs: `{ refused }`, `{ stopped }` for a pipeline that is none, or `{ out }`, the three buffers behind those that it reads. */
async function moduleOf(gpu, { code, buffers }) {
  const { result: module, why } = await watched(gpu, async () => {
    const own = gpu.createShaderModule({ code });
    const { messages } = await own.getCompilationInfo();
    return { own, first: messages.find(({ type }) => type === "error") };
  });
  // Where it is wrong is told in code units, and every character of these modules is one.
  if (module.first !== undefined || why !== undefined) return { refused: { why: module.first?.message ?? why, place: module.first?.offset ?? 0 } };
  if (buffers === null) return { out: [] };
  const { result: pipeline, why: stopped } = await watched(gpu, async () => {
    const entries = [0, 1, 2, 3, 4, 5].map((binding) => ({ binding, visibility: GPUShaderStage.COMPUTE, buffer: { type: binding < 3 ? "read-only-storage" : "storage" } }));
    const groups = gpu.createBindGroupLayout({ entries });
    const layout = gpu.createPipelineLayout({ bindGroupLayouts: [groups] });
    return { groups, own: gpu.createComputePipeline({ layout, compute: { module: module.own } }) };
  });
  if (stopped !== undefined) return { stopped };
  const usage = GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST;
  const all = [0, 1, 2, 3, 4, 5].map(() => gpu.createBuffer({ size: bytesOf(buffers[0]).length, usage }));
  buffers.forEach((digits, i) => gpu.queue.writeBuffer(all[i], 0, bytesOf(digits)));
  const { why: broken } = await watched(gpu, async () => {
    const encoder = gpu.createCommandEncoder();
    const pass = encoder.beginComputePass();
    pass.setPipeline(pipeline.own);
    pass.setBindGroup(0, gpu.createBindGroup({ layout: pipeline.groups, entries: all.map((buffer, binding) => ({ binding, resource: { buffer } })) }));
    pass.dispatchWorkgroups(1);
    pass.end();
    gpu.queue.submit([encoder.finish()]);
  });
  if (broken !== undefined) return { stopped: broken };
  const out = await Promise.all(all.slice(3).map((buffer) => read(gpu, buffer)));
  for (const buffer of all) buffer.destroy();
  return { out: out.map(hex) };
}

let drawing;
/** The texels of a texture in a compressed format as numbers of `f32`, four for each, row after row. They are drawn and not computed: SwiftShader has nothing in a compressed texture that only a compute shader reads. */
async function texelsOf(gpu, { format, width, height, columns, bytes }) {
  const module = gpu.createShaderModule({
    code: `@group(0) @binding(0) var t: texture_2d<f32>;
      @vertex fn v(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f { return vec4f(f32(i % 2) * 4 - 1, f32(i / 2) * 4 - 1, 0, 1); }
      @fragment fn f(@builtin(position) p: vec4f) -> @location(0) vec4f { return textureLoad(t, vec2u(p.xy), 0); }`,
  });
  if (drawing?.gpu !== gpu) {
    drawing = { gpu, own: gpu.createRenderPipeline({ layout: "auto", vertex: { module }, fragment: { module, targets: [{ format: "rgba32float" }] } }) };
  }
  const blocks = bytesOf(bytes);
  const { result, why } = await watched(gpu, async () => {
    const texture = gpu.createTexture({ size: [width, height], format, usage: GPUTextureUsage.COPY_DST | GPUTextureUsage.TEXTURE_BINDING });
    gpu.queue.writeTexture({ texture }, blocks, { bytesPerRow: columns, rowsPerImage: blocks.length / columns }, [width, height]);
    const target = gpu.createTexture({ size: [width, height], format: "rgba32float", usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC });
    const bytesPerRow = Math.ceil((width * 16) / 256) * 256;
    const copy = gpu.createBuffer({ size: bytesPerRow * height, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC });
    const encoder = gpu.createCommandEncoder();
    const pass = encoder.beginRenderPass({ colorAttachments: [{ view: target.createView(), loadOp: "clear", storeOp: "store" }] });
    pass.setPipeline(drawing.own);
    pass.setBindGroup(0, gpu.createBindGroup({ layout: drawing.own.getBindGroupLayout(0), entries: [{ binding: 0, resource: texture.createView() }] }));
    pass.draw(3);
    pass.end();
    encoder.copyTextureToBuffer({ texture: target }, { buffer: copy, bytesPerRow }, [width, height]);
    gpu.queue.submit([encoder.finish()]);
    const all = new Uint8Array(await read(gpu, copy));
    for (const own of [texture, target, copy]) own.destroy();
    return Array.from({ length: height }, (_, y) => hex(all.subarray(y * bytesPerRow, y * bytesPerRow + width * 16))).join("");
  });
  return why === undefined ? { texels: result } : { stopped: why };
}

/** What a shader reads of a frame of a video whose pixels are all the same: `{ out }`, one buffer with a number of `f32` for each component, or `{ refused }` where there are no such textures. */
async function frameOf(gpu, { code, frame }) {
  if (gpu.importExternalTexture === undefined) return { refused: { why: "no importExternalTexture", place: 0 } };
  const side = 16;
  const pixels = Uint8Array.from({ length: 4 * side * side }, (_, i) => frame[i % 4]);
  const source = new VideoFrame(pixels, { format: "RGBA", codedWidth: side, codedHeight: side, timestamp: 0 });
  const { result, why } = await watched(gpu, async () => {
    const pipeline = gpu.createComputePipeline({ layout: "auto", compute: { module: gpu.createShaderModule({ code }) } });
    const buffer = gpu.createBuffer({ size: 16, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC });
    const entries = [{ binding: 0, resource: gpu.importExternalTexture({ source }) }, { binding: 1, resource: { buffer } }];
    const encoder = gpu.createCommandEncoder();
    const pass = encoder.beginComputePass();
    pass.setPipeline(pipeline);
    pass.setBindGroup(0, gpu.createBindGroup({ layout: pipeline.getBindGroupLayout(0), entries }));
    pass.dispatchWorkgroups(1);
    pass.end();
    gpu.queue.submit([encoder.finish()]);
    return hex(await read(gpu, buffer));
  });
  source.close();
  return why === undefined ? { out: [result] } : { stopped: why };
}

/** The answers to the parts of a question, in their order. */
async function answer(question) {
  const out = [];
  for (const one of question) {
    const gpu = await device();
    out.push(await (one.frame !== undefined ? frameOf : one.code === undefined ? texelsOf : moduleOf)(gpu, one));
  }
  return out;
}
