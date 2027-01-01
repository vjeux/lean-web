// A GPU for the tests of WebGPU's conformance suite: its shaders are checked and run by the Lean program (spec 067 FR15). The interface is spec 026's, and this stands for it until its Lean is
// there. It has what the tests of shaders use, and of WebGPU's own rules only what they look at.
import { ask, hex } from "./ask.mjs";
import { blockOf, formatOf, isFilterable } from "./formats.mjs";

let last = 0;
/** The number that the Lean program knows something by. */
const number = () => ++last;

/** What a map has, whatever its key is. */
const orElse = (value, other) => (value === undefined ? other : value);

/** `GPUExtent3D`: a list or an object. */
const extent = (size) =>
  Symbol.iterator in size
    ? [size[0], orElse(size[1], 1), orElse(size[2], 1)]
    : [size.width, orElse(size.height, 1), orElse(size.depthOrArrayLayers, 1)];

/** `GPUOrigin3D`. */
const place = (origin = [0, 0, 0]) => (Symbol.iterator in origin ? [0, 1, 2].map((i) => orElse([...origin][i], 0)) : [origin.x ?? 0, origin.y ?? 0, origin.z ?? 0]);

/** The bytes that a buffer or a view of one has. */
const bytesOf = (data) => (ArrayBuffer.isView(data) ? Buffer.from(data.buffer, data.byteOffset, data.byteLength) : Buffer.from(data));

// ## Errors

export class GPUError {
  constructor(message) {
    this.message = message;
  }
}
export class GPUValidationError extends GPUError {}
export class GPUOutOfMemoryError extends GPUError {}
export class GPUInternalError extends GPUError {}
export class GPUPipelineError extends DOMException {
  constructor(message, { reason }) {
    super(message, "GPUPipelineError");
    Object.defineProperty(this, "reason", { value: reason });
  }
}

// ## The adapter

/** The limits of WebGPU §3.6.2, with their defaults. */
const LIMITS = {
  maxTextureDimension1D: 8192,
  maxTextureDimension2D: 8192,
  maxTextureDimension3D: 2048,
  maxTextureArrayLayers: 256,
  maxBindGroups: 4,
  maxBindGroupsPlusVertexBuffers: 24,
  maxImmediateSize: 64,
  maxBindingsPerBindGroup: 1000,
  maxDynamicUniformBuffersPerPipelineLayout: 8,
  maxDynamicStorageBuffersPerPipelineLayout: 4,
  maxSampledTexturesPerShaderStage: 16,
  maxSamplersPerShaderStage: 16,
  maxStorageBuffersPerShaderStage: 8,
  maxStorageBuffersInVertexStage: 8,
  maxStorageBuffersInFragmentStage: 8,
  maxStorageTexturesPerShaderStage: 4,
  maxStorageTexturesInVertexStage: 4,
  maxStorageTexturesInFragmentStage: 4,
  maxUniformBuffersPerShaderStage: 12,
  maxUniformBufferBindingSize: 65536,
  maxStorageBufferBindingSize: 134217728,
  minUniformBufferOffsetAlignment: 256,
  minStorageBufferOffsetAlignment: 256,
  maxVertexBuffers: 8,
  maxBufferSize: 268435456,
  maxVertexAttributes: 16,
  maxVertexBufferArrayStride: 2048,
  maxInterStageShaderVariables: 16,
  maxColorAttachments: 8,
  maxColorAttachmentBytesPerSample: 32,
  maxComputeWorkgroupStorageSize: 16384,
  maxComputeInvocationsPerWorkgroup: 256,
  maxComputeWorkgroupSizeX: 256,
  maxComputeWorkgroupSizeY: 256,
  maxComputeWorkgroupSizeZ: 64,
  maxComputeWorkgroupsPerDimension: 65535,
};
export class GPUSupportedLimits {
  constructor(asked = {}) {
    Object.assign(this, LIMITS);
    for (const [name, value] of Object.entries(asked)) if (value !== undefined) this[name] = value;
  }
}

/** The features that a device can have, each with the enable-extension of WGSL that it belongs to, if there is one (WGSL §4.1.1). */
const FEATURES = {
  "core-features-and-limits": null,
  "shader-f16": "f16",
  "clip-distances": "clip_distances",
  "dual-source-blending": "dual_source_blending",
  subgroups: "subgroups",
  "primitive-index": "primitive_index",
  "subgroup-size-control": "subgroup_size_control",
  "atomic-vec2u-min-max": "atomic_vec2u_min_max",
  "bgra8unorm-storage": null,
  "depth-clip-control": null,
  "depth32float-stencil8": null,
  "float32-blendable": null,
  "float32-filterable": null,
  "indirect-first-instance": null,
  "rg11b10ufloat-renderable": null,
  "texture-component-swizzle": null,
  "texture-compression-astc": null,
  "texture-compression-astc-sliced-3d": null,
  "texture-compression-bc": null,
  "texture-compression-bc-sliced-3d": null,
  "texture-compression-etc2": null,
  "texture-compression-unaligned": null,
  "texture-formats-tier1": null,
  "texture-formats-tier2": null,
};

/** The feature that another one brings with it (WebGPU §3.6.1.2). */
const BRINGS = {
  "texture-formats-tier2": "texture-formats-tier1",
  "texture-formats-tier1": "rg11b10ufloat-renderable",
  "subgroup-size-control": "subgroups",
};

/** WGSL §4.1.2. */
const LANGUAGE = [
  "readonly_and_readwrite_storage_textures",
  "packed_4x8_integer_dot_product",
  "unrestricted_pointer_parameters",
  "pointer_composite_access",
  "uniform_buffer_standard_layout",
  "subgroup_id",
  "subgroup_uniformity",
  "texture_and_sampler_let",
  "texture_formats_tier1",
  "linear_indexing",
  "immediate_address_space",
  "fragment_depth",
  "buffer_view",
  "swizzle_assignment",
  "atomic_vec2u_min_max",
];

const INFO = { vendor: "", architecture: "", device: "", description: "", subgroupMinSize: 4, subgroupMaxSize: 128, isFallbackAdapter: false };

/** The language features that the GPU has now. */
const language = new Set(LANGUAGE);

/** Do something on a GPU that lacks a language feature. */
export async function without(feature, run) {
  language.delete(feature);
  try {
    return await run();
  } finally {
    language.add(feature);
  }
}

export class GPUAdapter {
  features = new Set(Object.keys(FEATURES));
  limits = new GPUSupportedLimits();
  info = INFO;
  async requestDevice({ requiredFeatures = [], requiredLimits = {} } = {}) {
    const features = new Set(["core-features-and-limits"]);
    for (let feature of requiredFeatures) {
      if (!(feature in FEATURES)) throw new TypeError(`no feature ${feature}`);
      for (; feature !== undefined; feature = BRINGS[feature]) features.add(feature);
    }
    return new GPUDevice(features, new GPUSupportedLimits(requiredLimits));
  }
}
export class GPU {
  wgslLanguageFeatures = language;
  async requestAdapter() {
    return new GPUAdapter();
  }
  getPreferredCanvasFormat() {
    return "bgra8unorm";
  }
}

// ## The device

export class GPUDevice extends EventTarget {
  #scopes = [];
  #lose;
  constructor(features, limits) {
    super();
    this.features = features;
    this.limits = limits;
    this.adapterInfo = INFO;
    this.queue = new GPUQueue(this);
    this.label = "";
    this.lost = new Promise((resolve) => (this.#lose = resolve));
  }
  destroy() {
    this.#lose({ reason: "destroyed", message: "" });
  }

  /** WebGPU §22.4: the innermost scope that takes such an error has the first one. */
  raise(error, filter = "validation") {
    const scope = this.#scopes.findLast((scope) => scope.filter === filter);
    if (scope === undefined) throw error;
    scope.error ??= error;
  }
  pushErrorScope(filter) {
    this.#scopes.push({ filter, error: null });
  }
  async popErrorScope() {
    const scope = this.#scopes.pop();
    if (scope === undefined) throw new DOMException("no error scope", "OperationError");
    return scope.error;
  }

  createShaderModule({ code }) {
    return new GPUShaderModule(this, code);
  }
  /** A pipeline, and what is wrong with it if it has an error. */
  #pipeline(make) {
    const pipeline = make();
    return { pipeline, error: pipeline.refused === undefined ? null : new GPUValidationError(pipeline.refused) };
  }
  #raised({ pipeline, error }) {
    if (error !== null) this.raise(error);
    return pipeline;
  }
  async #promised({ pipeline, error }) {
    if (error !== null) throw new GPUPipelineError(error.message, { reason: "validation" });
    return pipeline;
  }
  createComputePipeline(descriptor) {
    return this.#raised(this.#pipeline(() => new GPUComputePipeline(this, descriptor)));
  }
  createComputePipelineAsync(descriptor) {
    return this.#promised(this.#pipeline(() => new GPUComputePipeline(this, descriptor)));
  }
  createRenderPipeline(descriptor) {
    return this.#raised(this.#pipeline(() => new GPURenderPipeline(this, descriptor)));
  }
  createRenderPipelineAsync(descriptor) {
    return this.#promised(this.#pipeline(() => new GPURenderPipeline(this, descriptor)));
  }
  createBuffer(descriptor) {
    return new GPUBuffer(descriptor);
  }
  createTexture(descriptor) {
    return new GPUTexture(this, descriptor);
  }
  createSampler(descriptor = {}) {
    return new GPUSampler(descriptor);
  }
  importExternalTexture(descriptor) {
    return new GPUExternalTexture(this, descriptor);
  }
  createQuerySet({ count }) {
    return new GPUQuerySet(count);
  }
  createBindGroupLayout({ entries }) {
    return new GPUBindGroupLayout([...entries]);
  }
  createPipelineLayout({ bindGroupLayouts }) {
    return new GPUPipelineLayout([...bindGroupLayouts]);
  }
  createBindGroup({ layout, entries }) {
    return new GPUBindGroup(layout, [...entries]);
  }
  createCommandEncoder() {
    return new GPUCommandEncoder();
  }
  createRenderBundleEncoder() {
    return new GPURenderBundleEncoder([]);
  }
}

// ## Shaders

export class GPUShaderModule {
  #messages;
  constructor(device, code) {
    this.id = number();
    const enable = [...device.features].map((feature) => FEATURES[feature]).filter((name) => name != null);
    const said = ask({ ask: "module", id: this.id, code, enable, ...(language.size < LANGUAGE.length && { language: [...language] }) });
    // The places are those of the text, by its code points; no test looks at them.
    const message = (type, message) => ({ type, message, lineNum: 0, linePos: 0, offset: 0, length: 0 });
    this.#messages = (said.messages ?? []).map(([type, text]) => message(type, text));
    if (said.refused !== undefined) {
      this.#messages.push(message("error", said.refused));
      device.raise(new GPUValidationError(said.refused));
    }
  }
  async getCompilationInfo() {
    return { messages: this.#messages };
  }
}

/** The bits of a `double` of WebIDL: a number that is finite, for JSON has only integers here. */
const double = (value) => {
  if (!Number.isFinite(+value)) throw new TypeError("not a finite number");
  const bytes = Buffer.alloc(8);
  bytes.writeDoubleBE(+value);
  return bytes.toString("hex");
};

/** What the Lean program needs of a `GPUProgrammableStage`. */
const stageOf = ({ module, entryPoint, constants = {} }) => ({
  module: module.id,
  ...(entryPoint !== undefined && { entry: entryPoint }),
  constants: Object.entries(constants).map(([name, value]) => [name, double(value)]),
});

class Pipeline {
  #layout;
  constructor(layout) {
    this.id = number();
    this.#layout = layout;
  }
  getBindGroupLayout(index) {
    return this.#layout === "auto" ? new GPUBindGroupLayout([]) : this.#layout.groups[index];
  }
}
export class GPUComputePipeline extends Pipeline {
  constructor(device, { layout, compute }) {
    super(layout);
    this.refused = ask({ ask: "compute pipeline", id: this.id, ...stageOf(compute) }).refused;
  }
}

/** Members whose numbers are of the type `float`, as their bits. */
const doubles = (object, names) => ({ ...object, ...Object.fromEntries(names.filter((name) => object[name] !== undefined).map((name) => [name, double(object[name])])) });

export class GPURenderPipeline extends Pipeline {
  constructor(device, { layout, vertex, fragment, primitive = {}, multisample = {}, depthStencil }) {
    super(layout);
    const face = (own) => own && { ...own };
    this.refused = ask({
      ask: "render pipeline",
      id: this.id,
      vertex: stageOf(vertex),
      buffers: [...(vertex.buffers ?? [])].map((buffer) => (buffer == null ? null : { ...buffer, attributes: [...buffer.attributes] })),
      fragment: fragment === undefined ? null : stageOf(fragment),
      targets: [...(fragment?.targets ?? [])].map((target) => target ?? null),
      primitive,
      multisample: { ...multisample, ...(multisample.mask !== undefined && { mask: multisample.mask >>> 0 }) },
      depthStencil:
        depthStencil === undefined
          ? null
          : { ...doubles(depthStencil, ["depthBiasSlopeScale", "depthBiasClamp"]), stencilFront: face(depthStencil.stencilFront) ?? null, stencilBack: face(depthStencil.stencilBack) ?? null },
    }).refused;
  }
}

// ## Buffers and bindings

export class GPUBuffer {
  #ranges = null;
  #isWritten = false;
  constructor({ size, usage, label = "", mappedAtCreation = false }) {
    Object.assign(this, { id: number(), size, usage, label });
    ask({ ask: "buffer", id: this.id, size });
    if (mappedAtCreation) {
      this.#ranges = [];
      this.#isWritten = true;
    }
  }
  get mapState() {
    return this.#ranges === null ? "unmapped" : "mapped";
  }
  async mapAsync(mode) {
    this.#ranges = [];
    this.#isWritten = mode === GPUMapMode.WRITE;
  }
  getMappedRange(offset = 0, size = this.size - offset) {
    const bytes = this.read(offset, size);
    this.#ranges.push([offset, bytes]);
    return bytes;
  }
  unmap() {
    if (this.#isWritten) for (const [offset, bytes] of this.#ranges ?? []) this.write(offset, bytes);
    this.#ranges = null;
  }
  destroy() {}

  read(offset, size) {
    const { data } = ask({ ask: "read", buffer: this.id, offset, size });
    return new Uint8Array(Buffer.from(data, "hex")).buffer;
  }
  write(offset, bytes) {
    ask({ ask: "write", buffer: this.id, offset, data: hex(bytes) });
  }
}

// ## Textures and samplers

/** The numbers of levels and layers that a view has if its descriptor doesn't say them (WebGPU §6.2.1). */
const rest = (texture, { baseMipLevel, baseArrayLayer, dimension }) => ({
  mipLevelCount: texture.mipLevelCount - baseMipLevel,
  arrayLayerCount: dimension === "cube" ? 6 : dimension === "cube-array" || dimension === "2d-array" ? texture.depthOrArrayLayers - baseArrayLayer : 1,
});

export class GPUTextureView {
  constructor(texture, descriptor = {}) {
    const { format = texture.viewFormatOf(descriptor.aspect ?? "all"), aspect = "all", baseMipLevel = 0, baseArrayLayer = 0, swizzle = "rgba", label = "" } = descriptor;
    const dimension = descriptor.dimension ?? (texture.dimension === "2d" && texture.depthOrArrayLayers > 1 ? "2d-array" : texture.dimension);
    const { mipLevelCount, arrayLayerCount } = rest(texture, { baseMipLevel, baseArrayLayer, dimension });
    Object.assign(this, { texture, label });
    this.said = {
      texture: texture.id, format, dimension, aspect, baseMipLevel, baseArrayLayer, swizzle,
      mipLevelCount: descriptor.mipLevelCount ?? mipLevelCount, arrayLayerCount: descriptor.arrayLayerCount ?? arrayLayerCount,
      "can be filtered": isFilterable(format, texture.device.features),
    };
  }
}

export class GPUTexture {
  constructor(device, { size, format, usage, dimension = "2d", mipLevelCount = 1, sampleCount = 1, label = "" }) {
    const [width, height, depthOrArrayLayers] = extent(size);
    Object.assign(this, { id: number(), device, width, height, depthOrArrayLayers, format, usage, dimension, mipLevelCount, sampleCount, label });
    ask({ ask: "texture", id: this.id, format, size: [width, height, depthOrArrayLayers], volume: dimension === "3d", levels: mipLevelCount, samples: sampleCount });
  }
  viewFormatOf(aspect) {
    return aspect === "all" ? this.format : formatOf(this.format, aspect);
  }
  createView(descriptor) {
    return new GPUTextureView(this, descriptor);
  }
  destroy() {}

  /** Rows of texel blocks to a place of the texture, or from it: `each` is called for every one with where its bytes are in the buffer that is laid out so. */
  #slices({ mipLevel = 0, origin, aspect = "all" }, { offset = 0, bytesPerRow, rowsPerImage }, size, each) {
    const { width, height, bytes } = blockOf(formatOf(this.format, aspect));
    const [x, y, z] = place(origin);
    const [w, h, d] = extent(size);
    const [columns, rows] = [Math.ceil(w / width), Math.ceil(h / height)];
    const stride = bytesPerRow ?? columns * bytes;
    const isVolume = this.dimension === "3d";
    for (let slice = 0; slice < d; slice++) {
      const part = {
        texture: this.id, level: mipLevel, layer: isVolume ? 0 : z + slice, aspect,
        first: [x / width, y / height, isVolume ? z + slice : 0], count: [columns * this.sampleCount, rows, 1],
      };
      const start = offset + slice * stride * (rowsPerImage ?? rows);
      if (columns > 0 && rows > 0) each(part, Array.from({ length: rows }, (_, row) => [start + row * stride, columns * bytes * this.sampleCount]));
    }
  }
  write(place, bytes, layout, size) {
    this.#slices(place, layout, size, (part, rows) => ask({ ask: "write texels", ...part, data: Buffer.concat(rows.map(([at, count]) => bytes.subarray(at, at + count))).toString("hex") }));
  }
  read(place, buffer, layout, size) {
    this.#slices(place, layout, size, (part, rows) => {
      const bytes = Buffer.from(ask({ ask: "read texels", ...part }).data, "hex");
      rows.forEach(([at, count], i) => buffer.write(at, bytes.subarray(i * count, (i + 1) * count)));
    });
  }
  /** Copy texels to another texture. */
  copy(from, to, size) {
    const all = [];
    this.#slices(from, {}, size, (part) => all.push(ask({ ask: "read texels", ...part }).data));
    to.texture.#slices(to, {}, size, (part) => ask({ ask: "write texels", ...part, data: all.shift() }));
  }
}

export class GPUSampler {
  constructor(descriptor) {
    this.id = number();
    const { addressModeU = "clamp-to-edge", addressModeV = "clamp-to-edge", addressModeW = "clamp-to-edge", magFilter = "nearest", minFilter = "nearest" } = descriptor;
    const { mipmapFilter = "nearest", lodMinClamp = 0, lodMaxClamp = 32, compare, maxAnisotropy = 1 } = descriptor;
    ask({
      ask: "sampler", id: this.id, addressModeU, addressModeV, addressModeW, magFilter, minFilter, mipmapFilter, maxAnisotropy,
      lodMinClamp: double(lodMinClamp), lodMaxClamp: double(lodMaxClamp), ...(compare !== undefined && { compare }),
    });
  }
}

export class GPUQuerySet {
  constructor(count) {
    this.values = Array(count).fill(0);
  }
  destroy() {}
}

export class GPUBindGroupLayout {
  constructor(entries) {
    this.entries = entries;
  }
}
export class GPUPipelineLayout {
  constructor(groups) {
    this.groups = groups;
  }
}

// ## Pictures

/** The pixels of a picture (HTML §4.12.5.1.16), red, green, blue and alpha, which is not in the colors. */
export class ImageData {
  constructor(width, height) {
    Object.assign(this, { width, height, data: new Uint8ClampedArray(4 * width * height) });
  }
}

/** A canvas without an element (HTML §4.12.5.3). It can get pixels, and nothing draws on it here. */
export class OffscreenCanvas {
  constructor(width, height) {
    Object.assign(this, { width, height, pixels: new Uint8ClampedArray(4 * width * height) });
  }
  getContext(kind) {
    if (kind !== "2d") throw new Error(`a canvas has no context ${kind} here`);
    return {
      putImageData: (image, left, top) => {
        const width = image.width;
        for (let y = 0; y < image.height; y++) this.pixels.set(image.data.subarray(4 * width * y, 4 * width * (y + 1)), 4 * (this.width * (top + y) + left));
      },
    };
  }
}

/** A frame of a video (WebCodecs §9.4): here always the picture that a canvas has. */
export class VideoFrame {
  constructor(canvas) {
    const { width, height, pixels } = canvas;
    Object.assign(this, { width, height, pixels: pixels.slice() });
  }
  close() {}
}

/** The colors of some pixels multiplied by their alpha, as the bytes of `rgba8unorm`. */
const premultiplied = (pixels) => pixels.map((value, i) => (i % 4 === 3 ? value : (value * pixels[i | 3]) / 255));

/** A frame for a shader (WebGPU §6.4.1): “converting the current image contents of source into the color space descriptor.colorSpace with unpremultiplied alpha”. */
export class GPUExternalTexture {
  constructor(device, { source: { width, height, pixels }, label = "" }) {
    this.label = label;
    const texture = new GPUTexture(device, { size: [width, height], format: "rgba8unorm", usage: GPUTextureUsage.TEXTURE_BINDING });
    texture.write({ texture }, Buffer.from(pixels), {}, [width, height]);
    this.said = texture.createView().said;
  }
}

export class GPUBindGroup {
  #entries;
  constructor(layout, entries) {
    this.#entries = entries.map(({ binding, resource }) => {
      if (resource instanceof GPUTexture) return { binding, view: resource.createView().said };
      if (resource instanceof GPUTextureView || resource instanceof GPUExternalTexture) return { binding, view: resource.said };
      if (resource instanceof GPUSampler) return { binding, sampler: resource.id };
      const { buffer, offset = 0, size = buffer?.size - offset } = resource instanceof GPUBuffer ? { buffer: resource } : resource;
      return { binding, buffer: buffer.id, offset, size };
    });
    const isDynamic = ({ buffer }) => buffer?.hasDynamicOffset;
    this.dynamic = layout.entries.filter(isDynamic).map(({ binding }) => binding).sort((a, b) => a - b);
  }
  /** What is bound, with the offsets that the pass gives. */
  bound(group, offsets) {
    return this.#entries.map((entry) => {
      const place = this.dynamic.indexOf(entry.binding);
      return { group, ...entry, ...(place >= 0 && { offset: entry.offset + offsets[place] }) };
    });
  }
}

// ## Commands

export class GPUCommandBuffer {
  constructor(commands) {
    this.commands = commands;
  }
}

/** Run a shader. */
const run = (device, request) => {
  const said = ask(request);
  if (said.refused !== undefined) device.raise(new GPUValidationError(said.refused));
};

/** What all encoders have. */
class Encoder {
  pushDebugGroup() {}
  popDebugGroup() {}
  insertDebugMarker() {}
}

class Pass extends Encoder {
  #groups = [];
  #immediates = Buffer.alloc(LIMITS.maxImmediateSize);
  constructor(commands) {
    super();
    this.commands = commands;
  }
  /** What is set and bound now, for a bundle that begins or ends here. */
  forget() {
    this.#groups = [];
  }
  setPipeline(pipeline) {
    this.pipeline = pipeline;
  }
  setBindGroup(index, group, offsets = [], start = 0, length = offsets.length) {
    // A command that is recorded keeps the groups that were set when it was.
    this.#groups = [...this.#groups];
    this.#groups[index] = group?.bound(index, [...offsets].slice(start, start + length)) ?? [];
  }
  setImmediates(offset, data, dataOffset = 0, size) {
    const width = ArrayBuffer.isView(data) ? (data.BYTES_PER_ELEMENT ?? 1) : 1;
    const bytes = ArrayBuffer.isView(data) ? Buffer.from(data.buffer, data.byteOffset, data.byteLength) : Buffer.from(data);
    const from = dataOffset * width;
    this.#immediates = Buffer.from(this.#immediates);
    bytes.copy(this.#immediates, offset, from, size === undefined ? bytes.length : from + size * width);
  }
  /** What the shaders find when the command runs. */
  bound() {
    return { bindings: this.#groups.flat().filter((entry) => entry !== undefined), immediates: this.#immediates.toString("hex") };
  }
  end() {}
}

export class GPUComputePassEncoder extends Pass {
  dispatchWorkgroups(x, y = 1, z = 1) {
    const request = { ask: "dispatch", pipeline: this.pipeline.id, count: [x, y, z], ...this.bound() };
    this.commands.push((device) => run(device, request));
  }
  dispatchWorkgroupsIndirect(buffer, offset) {
    const request = { ask: "dispatch", pipeline: this.pipeline.id, ...this.bound() };
    this.commands.push((device) => run(device, { ...request, count: [...new Uint32Array(buffer.read(offset, 12))] }));
  }
}

/** The arguments of a draw, from a buffer: four or five numbers (WebGPU §17.2.1). */
const indirect = (buffer, offset, isIndexed) => {
  const [count, instances, first, ...others] = new Uint32Array(buffer.read(offset, isIndexed ? 20 : 16));
  return isIndexed ? { indexed: true, count, instances, first, baseVertex: others[0] | 0, firstInstance: others[1] } : { count, instances, first, firstInstance: others[0] };
};

/** What draws: a pass, or a bundle. Each command is a function of the state that a pass gives. */
class Drawing extends Pass {
  #vertexBuffers = [];
  #indexBuffer = null;
  setVertexBuffer(slot, buffer, offset = 0, size) {
    this.#vertexBuffers = [...this.#vertexBuffers];
    this.#vertexBuffers[slot] = buffer == null ? null : { buffer: buffer.id, offset, size: size ?? buffer.size - offset };
  }
  setIndexBuffer(buffer, format, offset = 0, size = buffer.size - offset) {
    this.#indexBuffer = { buffer: buffer.id, format, offset, size };
  }
  #draw(call) {
    const vertexBuffers = Array.from(this.#vertexBuffers, (one) => one ?? null);
    const request = { ask: "draw", pipeline: this.pipeline.id, "buffers of vertices": vertexBuffers, "buffer of indices": this.#indexBuffer, ...this.bound() };
    this.issue((device, state) => run(device, { ...request, ...state, call: call() }));
  }
  draw(count, instances = 1, first = 0, firstInstance = 0) {
    this.#draw(() => ({ count, instances, first, firstInstance }));
  }
  drawIndexed(count, instances = 1, first = 0, baseVertex = 0, firstInstance = 0) {
    this.#draw(() => ({ indexed: true, count, instances, first, baseVertex, firstInstance }));
  }
  drawIndirect(buffer, offset) {
    this.#draw(() => indirect(buffer, offset, false));
  }
  drawIndexedIndirect(buffer, offset) {
    this.#draw(() => indirect(buffer, offset, true));
  }
  forget() {
    super.forget();
    this.#vertexBuffers = [];
    this.#indexBuffer = null;
    this.pipeline = undefined;
  }
}

export class GPURenderBundleEncoder extends Drawing {
  #all = [];
  issue(command) {
    this.#all.push(command);
  }
  finish() {
    return new GPURenderBundle(this.#all);
  }
}
export class GPURenderBundle {
  constructor(commands) {
    this.commands = commands;
  }
}

/** What is drawn into, as the Lean program knows it. */
const targetOf = (own, slice = 0) => ({ view: (own instanceof GPUTexture ? own.createView() : own).said, slice });

export class GPURenderPassEncoder extends Drawing {
  #state;
  #ends = [];
  constructor(commands, { colorAttachments, depthStencilAttachment }) {
    super(commands);
    const colors = [...colorAttachments].map((own) => (own == null ? null : targetOf(own.view, own.depthSlice)));
    const depthStencil = depthStencilAttachment === undefined ? null : targetOf(depthStencilAttachment.view);
    const { view } = colors.find((own) => own !== null) ?? depthStencil;
    const { texture } = [...colorAttachments, depthStencilAttachment].map((own) => own?.view).map((own) => (own instanceof GPUTexture ? own.createView() : own)).find((own) => own?.said.texture === view.texture);
    const [width, height] = [texture.width, texture.height].map((size) => Math.max(1, size >> view.baseMipLevel));
    this.#state = { colors, depthStencil, viewport: [0, 0, width, height, 0, 1].map(double), scissor: [0, 0, width, height], "constant for blending": [0, 0, 0, 0].map(double), "reference for the stencil": 0 };
    [...colorAttachments].forEach((own, i) => {
      if (own == null) return;
      const { r = 0, g = 0, b = 0, a = 0 } = Symbol.iterator in (own.clearValue ?? {}) ? Object.fromEntries([...own.clearValue].map((x, i) => ["rgba"[i], x])) : (own.clearValue ?? {});
      if (own.loadOp === "clear") commands.push(() => ask({ ask: "clear", ...colors[i], color: [r, g, b, a].map(double) }));
      if (own.resolveTarget !== undefined) this.#ends.push(() => ask({ ask: "resolve", from: colors[i], to: targetOf(own.resolveTarget) }));
    });
    const { depthLoadOp, depthClearValue = 0, stencilLoadOp, stencilClearValue = 0 } = depthStencilAttachment ?? {};
    const cleared = { ...(depthLoadOp === "clear" && { depth: [double(depthClearValue)] }), ...(stencilLoadOp === "clear" && { stencil: [double(stencilClearValue)] }) };
    if (Object.keys(cleared).length > 0) commands.push(() => ask({ ask: "clear", ...depthStencil, ...cleared }));
  }
  issue(command) {
    const state = this.#state;
    this.commands.push((device) => command(device, state));
  }
  #set(more) {
    this.#state = { ...this.#state, ...more };
  }
  setViewport(...numbers) {
    this.#set({ viewport: numbers.map(double) });
  }
  setScissorRect(x, y, width, height) {
    this.#set({ scissor: [x, y, x + width, y + height] });
  }
  setBlendConstant(color) {
    this.#set({ "constant for blending": (Symbol.iterator in color ? [...color] : [color.r, color.g, color.b, color.a]).map(double) });
  }
  setStencilReference(stencilReference) {
    this.#set({ "reference for the stencil": stencilReference });
  }
  executeBundles(bundles) {
    for (const { commands } of bundles) commands.forEach((command) => this.issue(command));
    this.forget();
  }
  end() {
    this.commands.push(...this.#ends);
  }
}

export class GPUCommandEncoder extends Encoder {
  #commands = [];
  beginComputePass() {
    return new GPUComputePassEncoder(this.#commands);
  }
  beginRenderPass(descriptor) {
    return new GPURenderPassEncoder(this.#commands, descriptor);
  }
  copyBufferToTexture({ buffer, ...layout }, to, size) {
    this.#commands.push(() => to.texture.write(to, Buffer.from(buffer.read(0, buffer.size)), layout, size));
  }
  copyTextureToBuffer(from, { buffer, ...layout }, size) {
    this.#commands.push(() => from.texture.read(from, buffer, layout, size));
  }
  copyTextureToTexture(from, to, size) {
    this.#commands.push(() => from.texture.copy(from, to, size));
  }
  copyBufferToBuffer(from, ...rest) {
    const [fromOffset, to, toOffset, size] = rest[0] instanceof GPUBuffer ? [0, rest[0], 0, rest[1]] : rest;
    const all = size ?? from.size - fromOffset;
    this.#commands.push(() => ask({ ask: "copy", from: from.id, start: fromOffset, buffer: to.id, offset: toOffset, size: all }));
  }
  clearBuffer(buffer, offset = 0, size = buffer.size - offset) {
    this.#commands.push(() => buffer.write(offset, new Uint8Array(size)));
  }
  finish() {
    return new GPUCommandBuffer(this.#commands);
  }
}

export class GPUQueue {
  constructor(device) {
    this.device = device;
  }
  submit(buffers) {
    for (const { commands } of buffers) for (const command of commands) command(this.device);
  }
  async onSubmittedWorkDone() {}
  writeTexture(to, data, layout, size) {
    to.texture.write(to, bytesOf(data), layout, size);
  }
  /** All of a picture, to a texture that has its bytes for its texels (WebGPU §19.2). */
  copyExternalImageToTexture({ source: { width, height, pixels }, origin, flipY = false }, to, size) {
    const [w, h] = extent(size);
    if (origin !== undefined || flipY || to.texture.format !== "rgba8unorm" || w !== width || h !== height) throw new Error("a part of a picture, and another format, are not here");
    to.texture.write(to, Buffer.from(to.premultipliedAlpha ? premultiplied(pixels) : pixels), {}, size);
  }
  writeBuffer(buffer, offset, data, dataOffset = 0, size) {
    const width = ArrayBuffer.isView(data) ? (data.BYTES_PER_ELEMENT ?? 1) : 1;
    const bytes = ArrayBuffer.isView(data) ? Buffer.from(data.buffer, data.byteOffset, data.byteLength) : Buffer.from(data);
    const from = dataOffset * width;
    buffer.write(offset, bytes.subarray(from, size === undefined ? bytes.length : from + size * width));
  }
}

// ## Flags

export const GPUBufferUsage = {
  MAP_READ: 1, MAP_WRITE: 2, COPY_SRC: 4, COPY_DST: 8, INDEX: 16, VERTEX: 32, UNIFORM: 64, STORAGE: 128, INDIRECT: 256, QUERY_RESOLVE: 512,
};
export const GPUTextureUsage = { COPY_SRC: 1, COPY_DST: 2, TEXTURE_BINDING: 4, STORAGE_BINDING: 8, RENDER_ATTACHMENT: 16, TRANSIENT_ATTACHMENT: 32 };
export const GPUShaderStage = { VERTEX: 1, FRAGMENT: 2, COMPUTE: 4 };
export const GPUMapMode = { READ: 1, WRITE: 2 };
export const GPUColorWrite = { RED: 1, GREEN: 2, BLUE: 4, ALPHA: 8, ALL: 15 };
