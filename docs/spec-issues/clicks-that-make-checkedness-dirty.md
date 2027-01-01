# A program's click leaves the checkedness of a checkbox to its attribute

**Section**: HTML (Review Draft of July 2026) §4.10.5, the legacy-pre-activation behavior for `input` elements, steps 1 and 2, with the dirty checkedness flag.

**What the text says.** The flag “must be set to true whenever the user interacts with the control in a way that changes the checkedness”, and the setter of `checked` sets it. The legacy-pre-activation behavior changes the checkedness and says nothing of the flag.

**The problem.** A click by a program is no user's, so the flag stays false, and the next change of the `checked` content attribute changes the box again that was just clicked. And even for a user's click, no step sets the flag.

**A program.**

```js
const box = document.createElement("input");
box.type = "checkbox";
box.click();
box.click();
box.setAttribute("checked", "");
console.log(box.checked);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `false`, run on Jan 1 2027, and also where the click was canceled. By the text it is `true`.

**What the transcription does.** The behavior for checkboxes and radio buttons sets the flag first. The correction is in `spec-data/html/2026-07/corrections.txt`, `clicks-that-make-checkedness-dirty`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
