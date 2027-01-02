# `change` of a `textarea`

**Section**: HTML (Review Draft of July 2026) §4.10.11 The `textarea` element, and §6.6.4 Processing model, the focus update steps, step 2.1.

**What the text says.** A `textarea` gets an `input` event “any time the user causes the element's raw value to change”. Of `change` its section says nothing. The focus update steps fire `change` in front of `blur`, and only “if _entry_ is an `input` element”.

**The problem.** By the text a `textarea` never has a `change` event, though the index of events has it “at controls when the user commits a value change”.

**A program.** Somebody types `a` into the field, and then the focus leaves it.

```js
const area = document.querySelector("textarea");
area.addEventListener("change", () => console.log("change"));
area.addEventListener("blur", () => console.log("blur"));
area.focus();
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `change` and then `blur`, and only `blur` when what was typed has been deleted again. They were run on Jan 2 2027.

**What the transcription does.** Step 2.1 is true of a `textarea` as well (`WaitsForAChangeEvent` in `spec-data/html/2026-07/focus.notation`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
