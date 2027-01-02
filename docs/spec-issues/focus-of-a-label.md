# `focus()` of a label

**Section**: HTML (Review Draft of July 2026) §6.6.6, the `focus()` method steps, step 2.

**What the text says.** “Run the focusing steps for this”. A `label` isn't a focusable area, and the steps to get the focusable area for an element know nothing of labels, so nothing happens.

**The problem.** In the browsers the labeled control gets the focus.

**A program.**

```js
document.body.innerHTML = "<label>a <input></label>";
const label = document.querySelector("label");
label.focus();
console.log(document.activeElement.localName);
label.blur();
console.log(document.activeElement.localName);
label.tabIndex = 0;
label.focus();
console.log(document.activeElement.localName);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `input`, `input` and `label`, run on Jan 1 2027. By the text it is `body`, `body` and `label`. So a label with a `tabindex` gets the focus itself, and `blur()` of a label does nothing to its control. Where a shadow root delegates the focus, or a `dialog` looks for what gets it, a label is passed over as by the text.

**What the transcription does.** `focus()` of a label that is no focusable area runs the focusing steps for its labeled control, if it has one. The correction is in `spec-data/html/2026-07/corrections.txt`, `focus-of-a-label`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
