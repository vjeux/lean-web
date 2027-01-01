# An interval without a duration in the loop for the first one

**Section.** SMIL Animation (Recommendation of September 4 2001) 3.6.8, `getFirstInterval` and `getNextInterval`.

## What the text says

The loop looks for "the first value in the begin list that is >= beginAfter". When the interval found ends before the document begins, it is too early: "Change beginAfter to find next interval, and loop", with `beginAfter = tempEnd`.

## The problem

An interval whose begin is its end is found again by the next round, for its begin is not less than its own end, so the loop never ends. The text takes care of one way to such an interval, an `end` that is equal to the begin, which it doesn't take twice. `repeatDur="0"` is another way: its value is a clock value, and only `repeatCount` "must be greater than 0". `getNextInterval` has no loop, but gives the same interval again each time it ends.

## A program

```html
<svg width="20" height="20">
  <rect x="1" y="1" width="2" height="2">
    <animate attributeName="x" from="0" to="8" begin="-1s;1s" dur="2s" repeatDur="0" fill="freeze"/>
  </rect>
</svg>
```

The first begin is at −1 second, and so is its end.

## What browsers do

Firefox 162 goes on to the begin at 1 second, and the rectangle is at 0 from then on. Chromium 159 and WebKit 27.2 take `repeatDur="0"` as if it weren't there. On Jan 1 2027 (`tests/operations/animation.js`, begin="-1s;1s" dur="2s" repeatDur="0" fill="freeze").

## What the transcription does

A begin that gave an interval without a duration isn't taken a second time: `GetTheFirstInterval` and `GetTheNextInterval` in `spec-data/smil-animation/20010904/timing.notation`.

## Known elsewhere

Not looked for.
