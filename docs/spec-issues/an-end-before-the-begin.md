# `endElement()` of an animation that waits

**Section.** SMIL Animation (Recommendation of September 4 2001) 6.2, and SVG Animations Level 2 (Editor's Draft of December 14 2026), interface `SVGAnimationElement`.

## What the text says

Each call of `endElement()` or `endElementAt()` "creates a single instance time (in the appropriate instance times list). These times are then interpreted as part of the semantics of lists of times". In a list the end of an interval is the first time that is not before its begin, and if all ends are before the begin there is no interval (3.6.8, `getFirstInterval`).

## The problem

An animation with `begin="3s"` that gets `endElement()` at 2 seconds has an end before its begin, so it should never play. It plays in every engine. An end that comes later than the begin, `endElementAt(2)` at 2 seconds, has no effect either.

## A program

```html
<svg width="20" height="20">
  <rect x="1" y="1" width="2" height="2">
    <animate attributeName="x" from="0" to="8" begin="3s" dur="4s"/>
  </rect>
</svg>
<script>
  const svg = document.querySelector("svg");
  svg.pauseAnimations(); svg.setCurrentTime(2);
  document.querySelector("animate").endElement();
  svg.setCurrentTime(4.5);
</script>
```

By the text the rectangle stays at 1.

## What browsers do

It is at 3 in Chromium 159, Firefox 162 and WebKit 27.2, as if `endElement()` had not been called. On Dec 31 2026 (`tests/operations/animation.js`, script: endElement of one that waits, and endElementAt 2 of one that waits).

## What the transcription does

An end that a method gives counts only while the element is active: `AddAnEndTime` in `spec-data/smil-animation/20010904/timing.notation`. The text has the same rule for events (3.6.4): "While the element is not active, any end specification of the event is ignored."

## Known elsewhere

Not looked for.
