# When the numbers in the descriptor of a memory or a table are converted

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5.3, the constructor of `Memory`, steps 2 and 3, and §5.4, the constructor of `Table`, steps 4 and 5; with Web IDL §3.2.17, step 4.1.

**What the text says.** The members `initial` and `maximum` of both descriptors are of the type `AddressValue`, which is `any`. Web IDL converts an argument before the steps of a constructor begin: for each member of a dictionary, in lexicographical order, it reads the property and converts the value, and to `any` no conversion calls the program. The constructor of `Memory` then has

> 2. Let _initial_ be ? AddressValueToU64(_descriptor_["initial"], _addrtype_).
> 3. If _descriptor_["maximum"] exists, let _maximum_ be ? AddressValueToU64(_descriptor_["maximum"], _addrtype_); otherwise, let _maximum_ be empty.

**The problem.** So all properties are read first, and both numbers are converted afterwards. Before memories of 64 bits were there the type was `[EnforceRange] unsigned long`, and each number was converted when it was read. The specification's own tests still want that (`test/js-api/memory/constructor.any.js` and `test/js-api/table/constructor.any.js`, “Order of evaluation for descriptor”), and the one for tables wants `element` first, which is not the lexicographical order.

**A program.**

```js
const seen = [];
new WebAssembly.Memory({
  get initial() { seen.push("initial"); return { valueOf() { seen.push("its number"); return 1; } }; },
  get maximum() { seen.push("maximum"); return 2; },
});
console.log(seen.join(", "));
```

By the text this logs `initial, maximum, its number`.

**What engines do.** V8 (Node 26.15.1, Chromium 159.0.8154.112), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `initial, its number, maximum`. For a table V8 and SpiderMonkey read `element` before the others, and JavaScriptCore reads `address` first. They were run on Jan 1 2027. What else differs between them is a row of the [disagreements](../disagreements.md#webassembly-javascript-interface), `wasm/order-of-a-descriptor`.

**What the transcription does.** AddressValueToU64 runs for a number as soon as it is read, and the constructors take what it gave. The members of a `TableDescriptor` are read with `element` in front. Both are steps that a dictionary's conversion asks for, `conversion of MemoryDescriptor.initial` and `order of TableDescriptor` (`spec-data/wasm-js-api/20261211/runs.notation`), and the corrections are in `corrections.txt` of this text and of Web IDL. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
