# `compositionupdate` and `beforeinput`

**Section**: UI Events of Feb 21 2026 §3.6.6 Input Events During Composition, and “UI Events Algorithms” (the algorithms beside it) §11.7 handle composition key, step 3.

**What the text says.** UI Events: “the `compositionupdate` MUST be dispatched after the `beforeinput` is sent, but before the `input` event is sent”. The algorithms fire a CompositionEvent with *"compositionupdate"* first, then an InputEvent with *"beforeinput"*, and note that the order is still to be agreed on.

**The problem.** The two texts of the same standard have the two events the other way round.

**A program.** Somebody composes `k` with an input method.

```js
for (const type of ["beforeinput", "compositionupdate", "input"]) input.addEventListener(type, () => console.log(type));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `compositionupdate`, `beforeinput`, `input`. They were run on Jan 2 2027; for Playwright's build of WebKit there is no way to be an input method.

**What the transcription does.** It has the steps of the algorithms, whose order is that of both browsers. The sentence of §3.6.6 and its table stay as they are; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
