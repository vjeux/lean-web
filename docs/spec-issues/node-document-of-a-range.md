# A range has no node document

**Section**: HTML (Review Draft of July 2026) §8.5.7 The `createContextualFragment()` method, step 6.

**What the text says.** Where no element is around the start of a range, the context is a new `body` element, made “given this's node document”. _This_ is a `Range`.

**The problem.** Only nodes have a node document (DOM §4.4). A range has a start node and an end node, which have one.

**A program.**

```js
const other = document.implementation.createHTMLDocument("");
const range = other.createRange();
console.log(range.createContextualFragment("<p>").ownerDocument === other);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `true`. They were run on Jan 1 2027.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `node-document-of-a-range`). It takes the node document of the range's start node, which step 2 has called _node_. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Repaired upstream since the review draft: on Jan 1 2027 the living standard makes the element “given _node_'s node document”.
