// What the programs of `programs.rs` use. What happens is a line of `lines`, in the order in which it happens: the calls of imports with their arguments, what the program's own objects are asked for, and how each call ends. In front of
// it stands the turn of the job queue in which it happens, so that a job more or less is seen.
"use strict";

// `lean-web-idl` asks for what an expression gives by this name.
var shown = (value) => JSON.stringify(value);
var lines = [];
// How much a program can say. One that calls itself from its imports would go on for ever: when it has said that much, each call of an import ends with an error, and none gets to call anything.
var MOST = 120;
var turn = 0;
// How many questions are among the lines, which an engine can have less of (`wasm/waiting-for-a-promise`): they take no room.
var questions = 0;
var isFull = () => lines.length - questions >= MOST;
var write = (text) => {
  if (!isFull()) lines.push(`${turn}: ${text}`);
};
// The clock: a job that makes the next one, until nothing has happened for a while.
var start = () => {
  const tick = (last, said) => {
    turn += 1;
    if (lines.length > said) tick.last = turn;
    if (!isFull() && turn < tick.last + 40) Promise.resolve().then(() => tick(tick.last, lines.length));
  };
  tick.last = 0;
  Promise.resolve().then(() => tick(0, 0));
};

var errors = new Map([TypeError, RangeError, SyntaxError, ReferenceError, EvalError, WebAssembly.RuntimeError, WebAssembly.LinkError, WebAssembly.CompileError, WebAssembly.SuspendError, WebAssembly.Exception].map((one) => [one.prototype, one.name]));
var own = new WebAssembly.Tag({ parameters: ["i32"] });
var other = new WebAssembly.Tag({ parameters: [] });
var show = (value) => {
  if (typeof value === "function") return "a function";
  if (typeof value !== "object" || value === null) return typeof value === "string" ? JSON.stringify(value) : Object.is(value, -0) ? "-0" : typeof value === "bigint" ? `${value}n` : String(value);
  const prototype = Object.getPrototypeOf(value);
  if (errors.has(prototype)) return errors.get(prototype) + (prototype === WebAssembly.Exception.prototype && value.is(own) ? ` ${value.getArg(own, 0)}` : "");
  if (Array.isArray(value)) return `[${value.map(show).join(", ")}]`;
  return prototype === Promise.prototype ? "a promise" : prototype === Set.prototype ? "a set" : "an object";
};

// A promise that is fulfilled, or rejected, after some turns with what the steps give.
var later = (turns, steps) => {
  let promise = Promise.resolve();
  for (let i = 1; i < turns; i++) promise = promise.then(() => undefined);
  return turns === 0 ? new Promise((resolve) => resolve(steps())) : promise.then(steps);
};
var asked = (name, value) => ({
  valueOf() {
    write(`${name} is asked`);
    return value;
  },
});
var refuses = (name) => ({
  valueOf() {
    write(`${name} refuses`);
    throw new EvalError("mine");
  },
});
var thenable = (name, value) => ({
  get then() {
    write(`${name} is asked for then`);
    return (fulfilled) => {
      write(`${name} is waited for`);
      fulfilled(value);
    };
  },
});
// A promise that says when somebody asks it for its constructor.
var noticed = (value) => Object.defineProperty(Promise.resolve(value), "constructor", { get: () => ((questions += 1), lines.push(`${turn}: constructor`), Promise) });
// An import: each call has the next of these answers, and the last one goes on.
var calls = (name, count, answers) => {
  let at = 0;
  return (...given) => {
    write(`${name}(${given.map(show).join(", ")})`);
    if (isFull()) throw "enough";
    return answers[at < answers.length - 1 ? at++ : at]();
  };
};
// How a call ends, and when, if it gives a promise.
var follow = (name, call) => {
  write(`call ${name}`);
  let result;
  try {
    result = call();
  } catch (error) {
    return write(`${name} throws ${show(error)}`);
  }
  if (!(result instanceof Promise)) return write(`${name} gives ${show(result)}`);
  write(`${name} goes on`);
  result.then(
    (value) => write(`${name} is fulfilled with ${show(value)}`),
    (error) => write(`${name} is rejected with ${show(error)}`),
  );
};
// The instance of a number: its exports are `i0` and, as functions that return promises, `p0`.
var make = (at, digits, imports) => {
  let exports = {};
  const module = new WebAssembly.Module(Uint8Array.fromHex(digits));
  try {
    ({ exports } = new WebAssembly.Instance(module, { m: { ...imports(), note: (n) => write(`note ${n}`), own, js: WebAssembly.JSTag } }));
  } catch (error) {
    write(`no instance ${at}: ${show(error)}`);
  }
  globalThis[`i${at}`] = exports;
  globalThis[`p${at}`] = Object.fromEntries(Object.entries(exports).map(([name, f]) => [name, WebAssembly.promising(f)]));
};
