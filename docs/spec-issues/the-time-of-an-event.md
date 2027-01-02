# The time of an event is asked for with a moment that nobody has coarsened

**Section**: DOM (Review Draft of December 2026) §2.5 Constructing events, the constructor's step 1 and create an event's step 3, beside High Resolution Time (Working Draft of November 6 2026) §2.2 and §4.

**What the text says.** A constructor runs the inner event creation steps “with this interface, null, now, and _eventInitDict_”, and create an event does it with “the time of the occurrence that the event is signaling”. They “Initialize _event_'s `timeStamp` attribute to the relative high resolution coarse time given _time_ and _event_'s relevant global object.”

**The problem.** That one is defined for “a moment from the monotonic clock _coarseTime_”, and is the duration from the time origin to it. A moment is what coarsen time gives; what a clock says by itself is an unsafe moment, and the steps for a duration assert that both ends are coarsened (§2.2). “Now” links to nothing in DOM, so the letter leaves it open whether a page gets the clock as it is, which is what High Resolution Time means to prevent (§11.1).

**A program.**

```js
const seen = new Set(), end = performance.now() + 40;
while (performance.now() < end) seen.add(new Event("x").timeStamp);
const sorted = [...seen].sort((a, b) => a - b);
console.log(Math.min(...sorted.slice(1).map((value, index) => value - sorted[index])) >= 0.09);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true`: `timeStamp` has the same steps as `performance.now()`, of 0.1 ms in the first and of 1 ms in the other two. Run on Jan 2 2027.

**What the transcription does.** “Now” is the coarsened shared current time with the isolation of the event's realm (`TheMomentOfTheOccurrence` in `spec-data/dom/2026-12/more.notation`). The steps stand as they are written, so there is no correction.

**Known elsewhere.** Not looked for yet.
