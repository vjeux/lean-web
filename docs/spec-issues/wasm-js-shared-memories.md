# Buffers of shared memories in the threads proposal's JavaScript API

**Clause**: WebAssembly's proposal for threads and atomics at its commit of Jul 30 2026, `document/js-api/index.bs`, The WebAssembly Namespace, Memories, by the place of the sentence there, and the proposal's overview, JavaScript API changes (its words are not repeated here).

**The problem.** The steps for a shared memory do not fit ECMA-262, or do what no engine does:

- **Memories, 6: a growable buffer.** It gets a slot with its length. ECMA-262 §25.2.2.3 knows a growable SharedArrayBuffer by another slot, [[ArrayBufferByteLengthData]], a block with the length that all agents read. With the slot of the proposal the buffer has a maximum and is no growable one, and its length stays when another agent grows the memory. The length that it starts with is the minimum of the memory's type, in pages and from when the type was made.
- **Memories, 8: refreshing.** A growable buffer gets another block. A shared memory has one block for as long as it is there: that is why nothing is detached.
- **Memories, 12: `toFixedLengthBuffer`.** For a shared memory it gives back the object that the memory has, a growable one too, so that there is no way back to a buffer of fixed length.
- **Memories, 17: growing through the buffer.** It asserts that the buffer is the object of exactly one memory. A buffer that the memory had before is none, and neither is one that has nothing to do with WebAssembly: `new SharedArrayBuffer(8, { maxByteLength: 16 }).grow(16)` would stop the run. After the memory has grown, it compares the new length with the one that the buffer has just got, and writes to a slot that the buffer does not have.
- **Memories, 19: the getter of `buffer`.** It gives back the object of the memory, whatever its length is. The overview makes a new one when the memory has grown, as another agent can have it do.

**A program.**

```js
const m = new WebAssembly.Memory({ initial: 1, maximum: 3, shared: true });
const old = m.toResizableBuffer();
m.toFixedLengthBuffer().growable; // false
old.grow(2 * 65536);
m.buffer.byteLength;              // 131072
```

**What engines do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give what the comments say, and grow a buffer that is no memory's. They were run on Dec 31 2026. Where they differ from each other is in [disagreements.md](../disagreements.md) (`wasm/buffers-of-shared-memories`).

**What the transcription does** (`spec-data/wasm-js-api/20261211/corrections.txt`, `wasm-js-shared-memories`, and `shared-memories.notation`). The published text goes on for shared memories as the proposal asks: a frozen SharedArrayBuffer over the memory's one block, which nothing detaches. A growable one has the block with the length. `toFixedLengthBuffer` makes a buffer of fixed length, growing finds the memory by its block, a buffer without a memory is left to ECMA-262, and the getter makes another buffer when the memory has grown. The IDL keeps `ArrayBuffer` as the type of `buffer`, where the proposal has `(ArrayBuffer or SharedArrayBuffer)`: nothing holds what the getter gives against it.

**Known elsewhere.** Not searched yet.
