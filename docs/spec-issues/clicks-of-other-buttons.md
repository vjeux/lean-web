# A program's click with another button than the first checks a checkbox

**Section**: DOM (Review Draft of December 2026) §2.9 Dispatching events, steps 6.5, 6.12 and 12 of dispatch, with HTML (Review Draft of July 2026) §4.10.5, the legacy-pre-activation behavior for `input` elements.

**What the text says.** An event activates its target when “_event_ is a `MouseEvent` object and _event_'s `type` attribute is ‘`click`’”. What `button` it names isn't asked. Pointer Events (Working Draft of December 17 2026) §11.4.2 says that a browser fires `click` for the primary button only, so an event with another one is a program's.

**The problem.** Such an event changes a checkbox or a radio button by the text, and it does in no browser.

**A program.**

```js
const box = document.body.appendChild(document.createElement("input"));
box.type = "checkbox";
box.dispatchEvent(new MouseEvent("click", { bubbles: true, cancelable: true, button: 1 }));
console.log(box.checked);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `false`, and the same for the buttons 2, 3 and 5 and for a radio button, in a document and outside of one. Nothing changes while the listeners run either, and no `input` or `change` is fired. The click is used up all the same: in a label, a `summary` or a button it opens and presses nothing. Run on Jan 2 2027. What other elements do with such a click differs: Firefox activates nothing, and the other two buttons, labels and a `summary` (`webidl/click-of-another-button` in `docs/disagreements.md`).

**What the transcription does.** A checkbox or radio button is activated by the first button only. The correction is in `spec-data/dom/2026-12/corrections.txt`, `clicks-of-other-buttons`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
