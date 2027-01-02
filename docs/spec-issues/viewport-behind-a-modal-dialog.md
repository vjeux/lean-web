# Behind a modal dialog the viewport of a page is inert

**Section**: HTML (Review Draft of July 2026) §6.3.1, blocked by a modal dialog, with §6.6.2, the table of focusable areas, and §6.6.4, the unfocusing steps, step 7, and the focusing steps.

**What the text says.** While a modal dialog is open, “every node that is connected to _document_, with the exception of the _subject_ element and its flat tree descendants, must become inert”. A `Document` is a node, and a node is connected when its root is a document, so the document itself is inert. Its viewport is a focusable area when it “is not inert”. What gives up the focus gives it to the viewport.

**The problem.** In a modal dialog nothing can give it up: `blur()` runs the focusing steps for the viewport, which is no focusable area then, and these steps end there. The element keeps the focus, and no event is fired.

**A program.**

```js
const dialog = document.body.appendChild(document.createElement("dialog")), input = dialog.appendChild(document.createElement("input"));
dialog.showModal();
const log = [];
input.onblur = () => log.push("blur");
input.blur();
console.log(document.activeElement.localName, log.join());
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `body blur`, run on Jan 2 2027. By the text it is `input` and nothing.

**What the transcription does.** A document isn't inert by a modal dialog, and everything in it is, but for the dialog. The correction is in `spec-data/html/2026-07/corrections.txt`, `viewport-behind-a-modal-dialog`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
