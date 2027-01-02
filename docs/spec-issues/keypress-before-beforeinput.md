# `keypress` comes before `beforeinput`

**Section**: UI Events (Working Draft of Feb 21 2026) §8.3.2 `keypress` event order, beside the algorithms of the same date, §8.3 fire key input events.

**What the text says.** “The `keypress` event type MUST be dispatched after the `beforeinput` event and before the `input` event associated with the same key.”

**The problem.** The algorithms that are published beside it have a note in front of the step that fires `beforeinput`: “Handle historical keypress event here. Return if cancelled.” So by them it comes first, and a canceled one leaves no `beforeinput` at all.

**A program.** Somebody presses `a` in a text field.

```js
for (const type of ["keypress", "beforeinput", "input"]) input.addEventListener(type, () => console.log(type));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `keypress`, `beforeinput`, `input`. They were run on Jan 2 2027.

**What the transcription does.** It fires `keypress` where the note of the algorithms has it, which is what browsers do; the sentence of §8.3.2 is not followed. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
