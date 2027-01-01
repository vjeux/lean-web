# The bytes of a module are given to a sub-serialization, which takes a JavaScript value

**Section**: WebAssembly Web API (Candidate Recommendation Draft of December 11 2026) §3 Serialization, beside HTML §2.7.3 and §2.7.6.

**What the text says.** “Set _serialized_.[[Bytes]] to the sub-serialization of _value_.[[Bytes]]”, and “Let _bytes_ be the sub-deserialization of _serialized_.[[Bytes]]”.

**The problem.** A sub-serialization “takes as input a value _subValue_, and returns StructuredSerializeInternal(_subValue_, _forStorage_, _memory_)” (HTML §2.7.3), whose first parameter is a JavaScript value. The [[Bytes]] of a module are a byte sequence (WebAssembly JavaScript Interface §4.1), which has none of the slots that the steps ask for, and no step is about it.

**A program.**

```js
const module = new WebAssembly.Module(Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0));
console.log(structuredClone(module) instanceof WebAssembly.Module);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true`. Run on Jan 1 2027.

**What the transcription does.** The bytes are kept as they are, since they don't depend on a realm (`spec-data/wasm-web-api/20261211/corrections.txt`, `bytes-of-a-cloned-module`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
