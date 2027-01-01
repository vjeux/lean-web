# A click that begins and ends an animation

**Section.** SMIL Animation (Recommendation of September 4 2001) 3.6.4 and 3.3.7.

## What the text says

Of an element that is active and has `restart="whenNotActive"`, the rules for events say that the end specifications of the event are used and the begin specifications are not, and: "It is important to notice that in no case is a single event occurrence used to resolve both a begin and end time on the same element."

3.3.7 has an example, `begin="click" dur="2s" repeatDur="indefinite" end="click" restart="whenNotActive"`, and says of a second click: "the click will just end the active duration and stop the animation. This is sometimes described as "toggle" activation."

## The problem

No engine stops the animation. The second click ends the interval, and begins the next one at the same moment.

## A program

```html
<svg width="20" height="20">
  <rect x="1" y="1" width="2" height="2">
    <animate attributeName="x" from="0" to="8" begin="click" dur="9s" end="click" restart="whenNotActive"/>
  </rect>
</svg>
```

With a click at 2 seconds and one at 3 seconds, there should be no interval after the second one, and `getStartTime()` should throw an *InvalidStateError*.

## What browsers do

`getStartTime()` is 3 after the second click in Chromium 159, Firefox 162 and WebKit 27.2, on Jan 1 2027 (`tests/operations/animation.js`, script: click for both, whenNotActive). `tests/profiles/svg/animations` has the same with a clock that runs.

With `end="click+1s"` the three differ: Chromium takes the first click for the end, too ([disagreements](../disagreements.md)).

The same without an `end`: for an element that is active and can't restart, 3.6.4 has the event ignored. With `begin="0s;click+3s" dur="4s" restart="whenNotActive"` and a click at 2 seconds, all three begin the element again at 5 seconds (`tests/operations/timing.js`, a click for a later begin while it plays, whenNotActive). Where the click gives a begin at once, as `begin="0s;click"` does, that begin is over before the element can begin again, and nothing is seen of it.

## What the transcription does

The event gives an end and a begin: `TakeAnEvent` in `spec-data/smil-animation/20010904/timing.notation`. With `restart="always"` it is a begin alone, and an element that does not play has no use for an end. With `whenNotActive` an event of `begin` alone gives a begin, too, which counts when it is behind the end.

## Known elsewhere

Not looked for.
