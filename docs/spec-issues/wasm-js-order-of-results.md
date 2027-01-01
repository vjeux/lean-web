# In which order the results of the WebAssembly JavaScript Interface have their members

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5, `instantiate`, and §5.1, `Module.exports` and `Module.imports`, with Web IDL §3.2.17, “convert an IDL dictionary to a JavaScript value”, step 3.1.

**What the text says.** The three give dictionaries: `WebAssemblyInstantiatedSource`, `ModuleExportDescriptor` and `ModuleImportDescriptor`. Web IDL makes the object of a dictionary:

> For each dictionary _dictionary_ in _dictionaries_, in order:
> 1. For each dictionary member _member_ declared on _dictionary_, in lexicographical order:

**The problem.** In lexicographical order `instance` comes before `module`, and `kind` before `module` and `name`. Nobody does that, and a program sees it with `Object.keys` and `JSON.stringify`.

**A program.**

```js
const empty = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0);
console.log(Object.keys(await WebAssembly.instantiate(empty)).join());
```

By the text this logs `instance,module`.

**What engines do.** V8 (Node 26.15.1, Chromium 159.0.8154.112), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `module,instance`, and give `name,kind` for an export and `module,name,kind` for an import: the order in which the text declares the members. They were run on Jan 1 2027. For dictionaries of other texts they do otherwise: Chromium and Node give `done,value` for a `ReadableStreamReadResult`, which is declared as `value`, `done`.

**What the transcription does.** These three have their members in the order of their declaration. That is a step that a dictionary's conversion asks for, `order of WebAssemblyInstantiatedSource` and so on (`spec-data/wasm-js-api/20261211/runs.notation`), and the correction is one of Web IDL (`spec-data/webidl/2026-09/corrections.txt`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
