# Options for an instance of a module that is compiled already

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5, the two declarations of `instantiate`; with Web IDL §3.6, the overload resolution algorithm.

**What the text says.**

```
Promise<WebAssemblyInstantiatedSource> instantiate(
    [AllowResizable] AllowSharedBufferSource bytes, optional object importObject, optional WebAssemblyCompileOptions options = {});

Promise<Instance> instantiate(
    Module moduleObject, optional object importObject);
```

**The problem.** With three arguments only the first declaration is left (Web IDL §3.6, step 4: an entry whose type list is not as long as the arguments is removed). A `Module` is no buffer source, so the promise is rejected with a *TypeError*. The specification's own test wants the instance (`test/js-api/constructor/instantiate.any.js`, “stray argument: Module argument”), and so did every version before the options were there.

**A program.**

```js
const module = new WebAssembly.Module(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0));
WebAssembly.instantiate(module, {}, {}).then((instance) => console.log(instance instanceof WebAssembly.Instance), (error) => console.log(error.name));
```

**What engines do.** V8 (Node 26.15.1, Chromium 159.0.8154.112), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `true`, and none of them reads a property of the third argument. They were run on Jan 1 2027. With a third argument that is no object the promise is fulfilled in V8 and SpiderMonkey and rejected in JavaScriptCore.

**What the transcription does.** The second declaration has a third argument, `optional any options`, that its steps do not look at (`spec-data/wasm-js-api/20261211/corrections-idl.txt`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
