# A String in the place of the list of builtins

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5, the dictionary `WebAssemblyCompileOptions`, with Web IDL §3.2.21, “convert a JavaScript value to an IDL sequence”, step 1.

**What the text says.** The member `builtins` is a `sequence<USVString>`. A value that is no Object is none:

> 1. If _V_ is not an Object, throw a `TypeError`.

**The problem.** So `{ builtins: "js-string" }` is a *TypeError*. It is an easy mistake, and in every engine the module is compiled as if nothing was named.

**A program.**

```js
const empty = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0);
console.log(WebAssembly.validate(empty, { builtins: "js-string" }));
```

By the text this throws a *TypeError*.

**What engines do.** V8 (Node 26.15.1, Chromium 159.0.8154.112), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `true`, and no builtin is on. They were run on Jan 1 2027. What they do with other values differs, so for those the text stands ([disagreements](../disagreements.md#webassembly-javascript-interface), `wasm/values-of-the-options`).

**What the transcription does.** A String is an empty list there. That is a step that a dictionary's conversion asks for, `conversion of WebAssemblyCompileOptions.builtins` (`spec-data/wasm-js-api/20261211/runs.notation`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
