# The text of `textInput` when a composition ends

**Section**: “UI Events Algorithms” (the algorithms beside UI Events of Feb 21 2026), §11.9 end composition, steps 2 and 4.

**What the text says.** Step 2 is “Set _result_ = fire a TextEvent with *"textInput"*, and _data_”, and step 4 “Let _data_ = the current composition candidate string”.

**The problem.** In step 2 _data_ has no value yet. Nobody gives these steps one: “end composition” has no parameter.

**A program.** Somebody composes `か` with an input method and accepts it.

```js
input.addEventListener("textInput", (event) => console.log(event.data));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `か`, the text that is accepted, which `compositionend` has as well. They were run on Jan 2 2027; for Playwright's build of WebKit there is no way to be an input method.

**What the transcription does.** Step 2 gives the event the composition candidate string (`spec-data/uievents/20260221/corrections.txt`, `text-of-an-accepted-composition`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
