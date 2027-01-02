// Runs the calls of a program one after the other, and says what each gives: an exception, an error of the device, or a value. The browsers and our own page have this same text, and `calls.rs` writes the programs.
//
// A call is `[name, on, method, arguments]`: what comes of it is called `name` from then on. Of the arguments, `{ "$": name }` is something that an earlier call gave, `{ "#": "NaN" }` a value that JSON has not, and
// `{ "bytes": "00ff" }` a `Uint8Array`. A method that begins with `#` is one of ours, below.

const FILTERS = ["validation", "out-of-memory", "internal"];
const ATTRIBUTES = ["label", "size", "usage", "mapState", "width", "height", "depthOrArrayLayers", "mipLevelCount", "sampleCount", "dimension", "format", "type", "count"];
const VALUES = { NaN, Infinity, "-Infinity": -Infinity, "-0": -0, undefined };

const bytesOf = (digits) => Uint8Array.fromHex(digits);
const hex = (bytes) => new Uint8Array(bytes).toHex();

let all;
/** A device with these features, and what belongs to it. */
async function prepare(features) {
  const adapter = await navigator.gpu.requestAdapter();
  const device = await adapter.requestDevice({ requiredFeatures: features });
  all = { gpu: navigator.gpu, adapter, device, queue: device.queue };
}

/** An argument as the program has it. */
function valueOf(given) {
  if (given === null || typeof given !== "object") return given;
  if (Array.isArray(given)) return given.map(valueOf);
  if ("$" in given) return all[given.$];
  if ("#" in given) return VALUES[given["#"]];
  if ("bytes" in given) return bytesOf(given.bytes);
  return Object.fromEntries(Object.entries(given).map(([name, one]) => [name, valueOf(one)]));
}

/** What a value shows of itself: its interface and its attributes. */
function shown(value) {
  if (value === undefined) return "undefined";
  if (value === null || typeof value !== "object") return value;
  if (value instanceof ArrayBuffer) return hex(value);
  const own = { is: value.constructor.name };
  for (const name of ATTRIBUTES) if (name in value) own[name] = value[name] ?? null;
  return own;
}

/** The bytes of a buffer, by a copy into one that can be mapped. */
async function bytesIn(buffer) {
  const { device } = all;
  const back = device.createBuffer({ size: buffer.size, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
  const encoder = device.createCommandEncoder();
  encoder.copyBufferToBuffer(buffer, 0, back, 0, buffer.size);
  device.queue.submit([encoder.finish()]);
  await back.mapAsync(GPUMapMode.READ);
  const bytes = back.getMappedRange().slice(0);
  back.destroy();
  return bytes;
}

const OURS = {
  /** Gives a canvas one pixel whose color is multiplied by its alpha, and copies it into a texture. */
  "#pixel": (texture, color) => {
    const { device, queue } = all;
    const source = new OffscreenCanvas(1, 1);
    const context = source.getContext("webgpu");
    context.configure({ device, format: "rgba8unorm", alphaMode: "premultiplied" });
    const encoder = device.createCommandEncoder();
    const view = context.getCurrentTexture().createView();
    encoder.beginRenderPass({ colorAttachments: [{ view, loadOp: "clear", storeOp: "store", clearValue: color.map((n) => n / 255) }] }).end();
    queue.submit([encoder.finish()]);
    queue.copyExternalImageToTexture({ source }, { texture }, [1]);
  },
  /** What is in a buffer. */
  "#bytes": async (buffer) => hex(await bytesIn(buffer)),
  /** Which of the 64-bit numbers in a buffer are 0: of a query nothing else is said. */
  "#flags": async (buffer) => Array.from(new BigUint64Array(await bytesIn(buffer)), (one) => one !== 0n),
  /** What is in a texture, by a copy into a buffer: `layout` is that of the buffer, and `size` the whole size in bytes. */
  "#texels": async (texture, size, place, layout, extent) => {
    const { device } = all;
    const buffer = device.createBuffer({ size, usage: GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST });
    const encoder = device.createCommandEncoder();
    encoder.copyTextureToBuffer({ texture, ...place }, { buffer, ...layout }, extent);
    device.queue.submit([encoder.finish()]);
    return hex(await bytesIn(buffer));
  },
  /** Writes into the range of a mapped buffer. */
  "#write": (buffer, offset, size, bytes) => new Uint8Array(buffer.getMappedRange(offset, size)).set(bytes.subarray(0, size)),
  /** What becomes of a request to map when something else is called while it waits. */
  "#mapping": async (buffer, mode, then) => {
    const first = buffer.mapAsync(mode).then(() => "mapped", (error) => error.name);
    const before = buffer.mapState;
    let second;
    try {
      second = then === "mapAsync" ? buffer.mapAsync(mode).then(() => "mapped", (error) => error.name) : buffer[then]();
    } catch (error) {
      second = error.name;
    }
    const all = [before, buffer.mapState, await first, String(await second), buffer.mapState];
    buffer.unmap();
    return all.join();
  },
  /** What is in the range of a mapped buffer. */
  "#range": (buffer, offset, size) => hex(buffer.getMappedRange(offset, size)),
  /** Whether a module has an error. */
  "#isModule": async (module) => !(await module.getCompilationInfo()).messages.some(({ type }) => type === "error"),
};

/** One call: what it throws or gives. */
async function called([name, on, method, given]) {
  const own = all[on];
  if (own === undefined) return { left: on };
  try {
    const values = given.map(valueOf);
    let result;
    if (method in OURS) result = OURS[method](own, ...values);
    else if (method.startsWith("get ")) result = own[method.slice(4)];
    else if (method.startsWith("set ")) own[method.slice(4)] = values[0];
    else result = own[method](...values);
    result = await result;
    if (name !== "_") all[name] = result;
    return { gives: shown(result) };
  } catch (error) {
    return { throws: error.name };
  }
}

/** All calls, each with the errors of the device that it makes. */
async function run(calls) {
  const said = [];
  for (const call of calls) {
    const isOfScopes = call[2].endsWith("ErrorScope");
    if (!isOfScopes) for (const filter of FILTERS) all.device.pushErrorScope(filter);
    const answer = await called(call);
    const errors = isOfScopes ? [] : await Promise.all(FILTERS.map(() => all.device.popErrorScope().catch((error) => error)));
    const own = errors.filter((error) => error !== null).map((error) => error.constructor.name);
    said.push(own.length === 0 ? answer : { ...answer, error: own.join() });
  }
  return said;
}

/** What the page of a browser answers: a program is asked with a device of its own. */
async function answer(question) {
  const out = [];
  for (const { features, calls } of question) {
    await prepare(features);
    const { device } = all;
    out.push(await run(calls));
    device.destroy();
  }
  return out;
}
