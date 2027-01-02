# `window.focus()` where the page has the focus already

**Section**: HTML (Review Draft of July 2026) §6.6.6, the `Window` `focus()` method steps, step 4.

**What the text says.** “Run the focusing steps with _current_”, the navigable of the window. Its focusable area is its active document, that is the viewport, so the viewport gets the focus.

**The problem.** By the text `window.focus()` takes the focus from the element that has it. In the browsers nothing happens when an element of that document has it.

**A program.**

```js
const input = document.body.appendChild(document.createElement("input"));
input.onblur = () => console.log("blur");
input.focus();
window.focus();
console.log(document.activeElement.localName);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `input`, run on Jan 1 2027. By the text it is `blur` and `body`. From a frame that has the focus, `window.focus()` of the page around it takes it, as the text says.

**What the transcription does.** The focusing steps run only when the focus is in another document. The correction is in `spec-data/html/2026-07/corrections.txt`, `focus-of-a-window-that-has-it`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
