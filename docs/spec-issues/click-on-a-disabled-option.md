# `click()` on an option that is disabled

**Section**: HTML (Review Draft of July 2026) §6.5, the `click()` method, step 1.

**What the text says.** “If this element is a form control that is disabled, then return.” Which form controls are disabled, §4.10.19.5 says: a `button`, `input`, `select`, `textarea` or form-associated custom element. An `option` has a rule of its own for when it is disabled (§4.10.10), and is no form control there.

**The problem.** So `click()` fires an event at a disabled `option`, or at an `optgroup` that is disabled.

**A program.**

```js
const option = document.createElement("option");
option.disabled = true;
option.onclick = () => console.log("clicked");
option.click();
console.log("end");
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `end` alone, run on Jan 1 2027. The same goes for a disabled `optgroup` and the options in it, and not for the options of a disabled `select` or `fieldset`. An event that a program dispatches itself runs the listeners of all of them.

**What the transcription does.** `click()` does nothing at an `option` or `optgroup` that is disabled. The correction is in `spec-data/html/2026-07/corrections.txt`, `click-on-a-disabled-option`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
