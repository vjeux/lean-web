# The length of a view that follows its buffer

**Clause**: Web IDL (Review Draft of September 2026) §2.13.34 Buffer source types: “get a copy of the bytes held by the buffer source”, steps 5.3 and 6.2; “byte length”, step 2; “write”, step 2, for a buffer and for a view.

**What the text says.**

> 5. If _jsBufferSource_ has a [[ViewedArrayBuffer]] internal slot, then: […]
>    3. Set _length_ to _jsBufferSource_.[[ByteLength]].
> 6. Otherwise: […]
>    2. Set _length_ to _jsBufferSource_.[[ArrayBufferByteLength]]. […]
> 8. Let _bytes_ be a new byte sequence of length equal to _length_.

**The problem.** ECMA-262 has had buffers that change their length since ES2024. A view of one that is made without a length follows the buffer, and its [[ByteLength]] is ~auto~, which is no number (§10.4.5, §25.3.2.1). A SharedArrayBuffer that can grow has no [[ArrayBufferByteLength]] but [[ArrayBufferByteLengthData]] (§25.2.2.1). And when the buffer of a view has become too short for it, the view still has its old [[ByteLength]], so the steps read bytes that are not there. `[AllowResizable]` lets all of these in.

**A program.**

```js
const module = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0];
const buffer = new ArrayBuffer(8, { maxByteLength: 16 });
new Uint8Array(buffer).set(module);
const follows = new Uint8Array(buffer), fixed = new Uint8Array(buffer, 0, 8);
console.log(WebAssembly.validate(follows)); // true
buffer.resize(4);
console.log(WebAssembly.validate(fixed));   // false
```

**What engines do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `true` for the first call, and for a growable SharedArrayBuffer and its views, with the length that the buffer has at that moment. For the second one V8 and SpiderMonkey log `false`, and JavaScriptCore throws a *TypeError* ([disagreements](../disagreements.md#webassembly-javascript-interface), `wasm/sources-of-bytes`). They were run on Jan 1 2027.

**What the transcription does.** The five steps ask how many bytes the view or the buffer has now, as ECMA-262 computes it (TypedArrayByteLength, GetViewByteLength, ArrayBufferByteLength), and that is 0 for one that is detached or out of bounds (`spec-data/webidl/2026-09/corrections.txt`, `length-of-a-view-that-follows-its-buffer`, with the helper in `definitions.notation`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
