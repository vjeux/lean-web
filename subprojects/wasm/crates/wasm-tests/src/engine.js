// What an engine makes of modules: a line of JSON for each line of JSON (spec 016 FR8). It runs in Node, and in the shells of SpiderMonkey and
// JavaScriptCore.
"use strict";

const argument = (text) => {
  const [type, digits] = text.split(":");
  return type === "i64" ? BigInt.asIntN(64, BigInt(digits)) : Number(BigInt.asIntN(32, BigInt(digits)));
};

const shown = (value) => (typeof value === "bigint" ? `i64:${BigInt.asUintN(64, value)}` : `i32:${value >>> 0}`);

const isExhausted = (error) => error instanceof RangeError || (typeof InternalError === "function" && error instanceof InternalError);

// How something ends that runs WebAssembly.
function ended(run) {
  try {
    const out = run();
    return { values: (out === undefined ? [] : Array.isArray(out) ? out : [out]).map(shown) };
  } catch (error) {
    if (error instanceof WebAssembly.RuntimeError) return { trap: error.message };
    if (error instanceof WebAssembly.Exception) return { exception: true };
    if (isExhausted(error)) return { exhausted: "frames" };
    return { broken: String(error) };
  }
}

const bytesOf = (digits) => {
  const bytes = new Uint8Array(digits.length / 2);
  for (let i = 0; i < bytes.length; i++) bytes[i] = parseInt(digits.slice(2 * i, 2 * i + 2), 16);
  return bytes;
};

// Why bytes are no valid module, if they are none. The body of a function may only be looked at when it is called, but for `validate`. JavaScriptCore looks at
// all of them at once when it is asked to, and says why; the other engines pass over what they don't know.
function refusal(bytes) {
  try {
    if (WebAssembly.validate(bytes)) return undefined;
  } catch (error) {
    return `validate throws ${error}`;
  }
  try {
    new WebAssembly.Module(bytes, { eagerValidate: true });
  } catch (error) {
    return error.message;
  }
  return "only by `validate`";
}

// An entry of a table. The name of an exported function is its index.
function entry(value) {
  if (value === null) return "null";
  if (typeof value === "function") return `f${value.name}`;
  return typeof value === "number" ? `i31:${value}` : "object";
}

// A checksum: FNV-1a with 32 bits.
const checksum = (bytes) => bytes.reduce((sum, byte) => Math.imul(sum ^ byte, 16777619), 2166136261) >>> 0;

// Each module gets what the one before it exports.
function run(modules, calls) {
  let exports = {};
  for (const bytes of modules) {
    try {
      exports = new WebAssembly.Instance(new WebAssembly.Module(bytes), { "": exports }).exports;
    } catch (error) {
      if (error instanceof WebAssembly.LinkError || error instanceof TypeError) return { unlinkable: error.message };
      return { start: ended(() => { throw error; }) };
    }
  }
  const answers = calls.map(({ name, args }) => ended(() => exports[name](...args.map(argument))));
  const memories = [];
  const tables = [];
  for (const value of Object.values(exports)) {
    if (value instanceof WebAssembly.Memory) {
      const memory = new Uint8Array(value.buffer);
      memories.push([memory.length, checksum(memory)]);
    } else if (value instanceof WebAssembly.Table) {
      const index = typeof value.length === "bigint" ? BigInt : Number;
      tables.push(Array.from({ length: Number(value.length) }, (_, i) => entry(value.get(index(i)))));
    }
  }
  return { calls: answers, memories, tables };
}

const isNode = typeof process === "object";

function answer({ version, modules, calls }) {
  if (version) return isNode ? process.versions : {};
  const all = modules.map(bytesOf);
  for (const bytes of all) {
    const refused = refusal(bytes);
    if (refused !== undefined) return { refused };
  }
  return calls ? run(all, calls) : { done: true };
}

if (isNode) {
  require("node:readline")
    .createInterface({ input: process.stdin })
    .on("line", (line) => process.stdout.write(`${JSON.stringify(answer(JSON.parse(line)))}\n`));
} else {
  // At the end of the input one of them says `null`, and the other goes on with empty lines.
  for (let line = readline(); line; line = readline()) print(JSON.stringify(answer(JSON.parse(line))));
}
