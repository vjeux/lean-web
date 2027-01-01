# An `iframe` in a document without a window gets a window

**Section**: HTML (Review Draft of July 2026) §4.8.5 The `iframe` element, its post-connection steps.

**What the text says.** When an `iframe` element becomes connected, the steps “create a new child navigable” for it. Those of `frame` (§16.3.3) return before that “if _insertedNode_'s root's browsing context is null”, and these do not ask.

**The problem.** “Create a new child navigable” begins with the element's node navigable and with “_element_'s node document's browsing context's top-level browsing context's group”. A document that `DOMParser` or `createHTMLDocument` made has neither, nor has the one that a template's contents belong to. So the steps ask null for its group.

**A program.**

```js
const own = new DOMParser().parseFromString("<iframe></iframe>", "text/html");
console.log(own.querySelector("iframe").contentWindow);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `null`. The same holds for a document of `createHTMLDocument` and for a template's contents. They were run on Jan 1 2027.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `iframe-without-a-browsing-context`). The steps return when the element's node document has no browsing context. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The standard has this step since Sep 21 2026 (whatwg/html#12925).
