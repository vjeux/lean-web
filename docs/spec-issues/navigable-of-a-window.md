# A `Window` has no node navigable, and no browsing context is closing

**Section**: HTML (Review Draft of July 2026) §7.2.2.4, the `frameElement` getter steps, step 1, and §7.2.2.1, the `closed` getter steps.

**What the text says.** For `frameElement`: “Let _current_ be this's node navigable.” For `closed`: “return true if this's browsing context is null or its is closing is true; otherwise false.”

**The problem.** The links say what is meant. “Node navigable” is “To get the node navigable of a node _node_, return the navigable whose active document is _node_'s node document” (§7.3.1), and a `Window` is no node and has no node document. “Is closing” is an item of a navigable (§7.3.1), and “its” is a browsing context here (§7.3.2), which has none. `name`, `top` and `parent` beside them ask for “this's navigable”, which §7.2.2 defines for a `Window`.

**A program.** In a page with an `iframe`:

```js
const element = document.querySelector("iframe");
console.log(element.contentWindow.frameElement === element, window.frameElement, window.closed);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true null false`. Run on Jan 1 2027. No window that is closing was tried.

**What the transcription does.** Both ask the window's navigable (`spec-data/html/2026-07/corrections.txt`, `navigable-of-a-window`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
