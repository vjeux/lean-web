# `blur()` of an element that can't have the focus any more

**Section**: HTML (Review Draft of July 2026) §6.6.4, the unfocusing steps, steps 2 and 6.

**What the text says.** “If _oldFocusTarget_ is inert, then return”, and “If _oldFocusTarget_ is not a focusable area, then return”.

**The problem.** An element that is disabled, hidden or made inert while it has the focus keeps it until the next rendering. Until then `blur()` does nothing by these two steps. In the browsers it works.

**A program.**

```js
const input = document.body.appendChild(document.createElement("input"));
input.focus();
input.disabled = true;
console.log(document.activeElement.localName);
input.blur();
console.log(document.activeElement.localName);
input.disabled = false;
input.focus();
input.inert = true;
input.blur();
console.log(document.activeElement.localName);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `input`, `body` and `body`, run on Jan 1 2027. By the text it is `input` three times.

**What the transcription does.** The two steps ask only whether the page has the focus at all, and whether it is an element that is to lose it. The correction is in `spec-data/html/2026-07/corrections.txt`, `blur-of-what-can-not-have-the-focus`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
