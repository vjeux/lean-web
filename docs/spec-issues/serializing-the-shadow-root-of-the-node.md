# The serialization of a fragment asks a node that it has not chosen yet for its shadow root

**Section**: HTML (Review Draft of July 2026) §13.3 Serializing HTML fragments, the HTML fragment serialization algorithm, step 4.

**What the text says.** Step 4 is for a shadow host and asks whether _current node_ is one. _Current node_ is introduced in step 5.1, for each child.

**The problem.** At step 4 there is no _current node_. The step is meant for the node that the algorithm is given: a tree that it is asked for stands in front of the children of its host.

**A program.**

```js
const host = document.createElement("div");
host.attachShadow({ mode: "open", serializable: true }).textContent = "in";
host.append("out");
console.log(host.getHTML({ serializableShadowRoots: true }));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `<template shadowrootmode="open" shadowrootserializable="">in</template>out`. They were run on Jan 1 2027.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `serializing-the-shadow-root-of-the-node`). Steps 4 and 4.1 ask the node that the algorithm is given. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported. The living standard has the same words on Jan 1 2027.
