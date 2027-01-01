// What the programs of `programs.rs` use. Each call of `say` has an entry in `lines`: what the call asked of the program's own operands, and then what came of it, as text that is the same for the same answer. No message of an error
// is shown, for that is the implementation's own.
"use strict";

// `lean-web-idl` asks for what an expression gives by this name.
var shown = (value) => JSON.stringify(value);
var lines = [];
var write = (text) => void lines.at(-1).push(text);

// The objects that go by a name: those that are there from the start, and then each that is shown, by the call that showed it first and a number of its own.
var known = new Map([[globalThis, "globalThis"], [WebAssembly, "WebAssembly"]]);
for (const name of ["Object", "Function", "Array", "Error", "TypeError", "RangeError", "SyntaxError", "Symbol", "Uint8Array", "ArrayBuffer"]) known.set(globalThis[name], name).set(globalThis[name].prototype, `${name}.prototype`);
for (const name of ["Module", "Instance", "Memory", "Table", "Global", "Tag", "Exception", "CompileError", "LinkError", "RuntimeError"]) known.set(WebAssembly[name], name).set(WebAssembly[name].prototype, `${name}.prototype`);

var errors = { __proto__: null, CompileError: 1, LinkError: 1, RuntimeError: 1, TypeError: 1, RangeError: 1, SyntaxError: 1, ReferenceError: 1, InternalError: 1, Error: 1 };
// The class of an error, by its prototype. An engine has a class of its own for a stack that is full.
var errorOf = (value) => {
  for (let o = value; o !== null; o = Object.getPrototypeOf(o)) if (known.has(o)) return known.get(o).split(".")[0];
  return value.name in errors ? value.name : "an error";
};

var show = (value, depth = 2) => {
  switch (typeof value) {
    case "string":
      return JSON.stringify(value);
    case "bigint":
      return `${value}n`;
    case "number":
      return Object.is(value, -0) ? "-0" : String(value);
    case "object":
    case "function":
      return value === null ? "null" : showObject(value, depth);
    default:
      return String(value);
  }
};

var kindOf = (object) => {
  const prototype = Object.getPrototypeOf(object);
  return typeof object === "function" ? "function" : prototype === null ? "no prototype" : (known.get(prototype) ?? "another prototype");
};

// An object by its class, with the properties of its own. One that was shown before has the name that it got then, so that what is the same object is seen.
var showObject = (object, depth) => {
  if (known.has(object)) return known.get(object);
  if (Error.isError(object)) return `${errorOf(object)}`;
  const kind = kindOf(object);
  const name = `#${lines.length}.${(count += 1)}`;
  known.set(object, name);
  if (depth === 0) return `${name} ${kind}`;
  if (kind === "Uint8Array.prototype") return `bytes ${object.length} ${object.slice(0, 16)}`;
  const fields = [];
  for (const key of Reflect.ownKeys(object)) {
    if (typeof object === "function" && key === "prototype") continue;
    const { value, get, writable, enumerable, configurable } = Object.getOwnPropertyDescriptor(object, key);
    // The names of functions on strings are the implementation's own (`wasm/names-of-functions`).
    fields.push(`${String(key)}${writable === false ? "-w" : ""}${enumerable ? "" : "-e"}${configurable ? "" : "-c"}: ${get ? "a getter" : show(value, depth - 1)}`);
  }
  return `${name} ${kind}${Object.isExtensible(object) ? "" : " fixed"} { ${fields.join(", ")} }`;
};

// What a call gives, or what it throws.
var count = 0;
var say = (call) => {
  lines.push([]);
  count = 0;
  let value;
  try {
    value = call();
  } catch (error) {
    write(`throws ${typeof error === "object" && error !== null && Error.isError(error) ? errorOf(error) : show(error)}`);
    return undefined;
  }
  write(show(value));
  return value;
};

// Operands that say what is asked of them.
var told = (name, value) => ({
  valueOf() {
    write(`${name} is asked for its value`);
    return value;
  },
  toString() {
    write(`${name} is asked for its text`);
    return String(typeof value === "object" ? "x" : value);
  },
});
var throws = (name) => ({
  valueOf() {
    write(`${name} throws`);
    throw new RangeError("mine");
  },
  toString() {
    write(`${name} throws for its text`);
    throw new RangeError("mine");
  },
});
var noticed = (name, object) =>
  new Proxy(object, {
    get(target, key) {
      write(`${name}.${String(key)}`);
      return target[key];
    },
    has(target, key) {
      write(`${String(key)} in ${name}`);
      return key in target;
    },
  });
// An object that no call has shown yet gets no name here: an engine can give a function more than it should (`wasm/functions-of-the-host`), and the names behind it stay the same.
var calls = (name, call) => (...given) => {
  const gets = (value) => ((typeof value === "object" && value !== null) || typeof value === "function") && !known.has(value) ? kindOf(value) : show(value);
  write(`${name} gets ${given.map(gets).join(", ")}`);
  return call();
};

// A value for a place where *undefined* is a value that is left out.
var given = (value) => {
  if (value === undefined) write("undefined is given");
  return value;
};

var bytes = (digits) => Uint8Array.fromHex(digits);
// The same bytes in the middle of others, and in a buffer that can be another size.
var inside = (all) => {
  const more = new Uint8Array(all.length + 6);
  more.set(all, 3);
  return more.subarray(3, 3 + all.length);
};
var following = (all) => {
  const buffer = new ArrayBuffer(all.length, { maxByteLength: all.length + 8 });
  const view = new Uint8Array(buffer);
  view.set(all);
  return view;
};

// A structure and an array that WebAssembly made (`modules::objects`, whose bytes stand here instead of the name).
var { s: aStruct, a: anArray } = new WebAssembly.Instance(new WebAssembly.Module(bytes("OBJECTS"))).exports;
aStruct = aStruct();
anArray = anArray();
known.set(aStruct, "the structure").set(anArray, "the array");
