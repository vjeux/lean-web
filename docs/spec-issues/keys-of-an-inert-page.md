# The keys of a page whose `body` is inert

**Section**: HTML (Review Draft of July 2026) §6.6.4 Processing model, “When a key event is to be routed in a top-level traversable”, step 5.

**What the text says.** Where no element has the focus, the event goes to the `body` or to the document element (step 4), and step 5 dispatches it only “if _target node_ is not inert”.

**The problem.** A page whose `body` or whose root is inert hears of no key at all, its `window` and its `document` neither, since nothing is dispatched. So a page can't make itself inert while it waits and still hear of Escape.

**A program.** Somebody presses F2 in each of them.

```js
addEventListener("keydown", (event) => console.log(event.target.localName), true);
document.body.inert = true;               // or document.documentElement.inert
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `body` for both, and `html` for an inert root without a `body`. They were run on Jan 2 2027. An element that had the focus and became inert gets no key in the first two, as the text says; WebKit sends it there.

**What the transcription does.** Step 5 asks whether the target is inert only for an element that has the focus itself (`spec-data/html/2026-07/corrections.txt`, `keys-of-an-inert-page`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
