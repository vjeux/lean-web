# Eight slips in the steps of a structured clone

**Section**: HTML (Review Draft of July 2026) §2.7.3 StructuredSerializeInternal and §2.7.6 StructuredDeserialize.

**What the text says, and what it needs.** Each place hands a value to ECMA-262 that doesn't fit there, or leaves out something that ECMA-262's own steps ask of the clone.

| Where | What is there | What is read | What shows it |
|---|---|---|---|
| §2.7.3, step 12 | a RegExp's [[RegExpMatcher]], [[OriginalSource]] and [[OriginalFlags]] | its [[RegExpRecord]] as well | `exec` asks a RegExp for it (ECMA-262 §22.2.7.2, step 26) |
| §2.7.6, step 11 | the same three slots of the clone | the same | the same |
| §2.7.3, step 14.4 | “Assert: _bufferSerialized_.[[Type]] is *"ArrayBuffer"*, …” | or an uninitialized value | the buffer of a view can be in the transfer list, and its Record gets its [[Type]] only when all is serialized (§2.7.7, steps 2.4 and 5.4) |
| §2.7.3, step 17.4 | IsDataDescriptor(_valueMessageDesc_) | not asked where there is no such property | the operation is given a Property Descriptor (ECMA-262 §6.2.6.2), and `new Error()` has no own *"message"* |
| §2.7.3, step 18.1 | “? OrdinaryGetOwnProperty(_value_, *"length"*)” | without the `?` | it returns a Property Descriptor or *undefined*, and no Completion Record (ECMA-262 §10.1.5.1) |
| §2.7.3, step 18.3 | [[Length]]: _valueLen_ | its mathematical value | the value of the property is a Number, and ArrayCreate takes an integer (ECMA-262 §10.4.2.2) |
| §2.7.6, steps 14 and 15 | a new `ArrayBuffer` whose [[ArrayBufferData]] “is” that of the serialization | a copy of its bytes | `BroadcastChannel` deserializes one serialization for each of its channels, and `history.state` again and again: two buffers would have the same bytes |

**A program.**

```js
console.log(structuredClone(/a/).exec("a")[0], structuredClone(new Error()).message, structuredClone([1, 2]).length);
const view = new Uint8Array([1, 2]);
console.log(structuredClone(view, { transfer: [view.buffer] }).length);
const [a, b, from] = [0, 1, 2].map(() => new BroadcastChannel("x"));
a.onmessage = (event) => { event.data[0] = 9; console.log("a", event.data[0]); };
b.onmessage = (event) => console.log("b", event.data[0]);
from.postMessage(new Uint8Array([1, 2]));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `a`, the empty String and `2`, then `2`, and then `9` for the one channel and `1` for the other. Run on Jan 1 2027.

**What the transcription does.** Each place has its correction in `spec-data/html/2026-07/corrections.txt` under the name of this page. [DIFFERENCES.md](../../DIFFERENCES.md) lists them. One more place is run as it is written: an error gets its prototype from “%Error.prototype%”, which is that of the running function's realm, while every other object is “in _targetRealm_”. WebKit does so, too, and the two others take the realm of the target ([disagreements.md](../disagreements.md)).

**Known elsewhere.** Not looked for yet.
