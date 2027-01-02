# The focus of the documents around a frame

**Section**: HTML (Review Draft of July 2026) §6.6.4, the focus update steps, and the unfocusing steps, steps 7 and 8.

**What the text says.** Each `Document` has a focused area. The focus update steps designate the new area in its own document (step 4.1), and nothing else. The unfocusing steps run the focusing steps for the viewport of “_oldChain_'s last entry”.

**The problem.** Three things don't fit together.

1. The currently focused area of a page is found from the top: as long as the focused area of a document is a frame, the search goes on in that frame. When the focus goes into a frame, nothing makes the frame the focused area of the document around it, so the search ends in front of it. In the browsers the frame is that.
2. When the focus leaves a frame, its document keeps its focused area by the text. In the browsers `activeElement` is the body there.
3. In a frame the last entry of a focus chain is the navigable around it, and not a document, so the steps for `blur()` ask for the viewport of something that has none. In the browsers the document of the frame keeps the focus.

**A program.**

```js
const frame = document.body.appendChild(document.createElement("iframe")), inner = frame.contentDocument;
const outside = document.body.appendChild(document.createElement("input")), inside = inner.body.appendChild(inner.createElement("input"));
const log = () => console.log(document.activeElement.localName, inner.activeElement.localName, inner.hasFocus());
inside.focus(); log();
inside.blur(); log();
inside.focus(); outside.focus(); log();
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `iframe input true`, `iframe body true` and `input body false`, run on Jan 1 2027.

**What the transcription does.** An area of the old chain loses the focus before its `blur` is fired, and so do the documents around a frame that is left, up to one that the new area is in, too. A document that gets the focus gives it to the frames around it. `blur()` leaves the focus to the document of the element. The corrections are in `spec-data/html/2026-07/corrections.txt`, `focus-between-documents`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** Not looked for yet.
