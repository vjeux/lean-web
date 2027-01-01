# A moveto inside the path of a discrete motion

**Section.** SVG Animations Level 2 (Editor's Draft of December 14 2026), `animateMotion`, under `path`.

## What the text says

"When a path is combined with "discrete", "linear" or "spline" 'calcMode' settings, and if attribute 'keyPoints' is not provided, the number of values is defined to be the number of points defined by the path, unless there are "move to" commands within the path. … A "move to" command does not count as an additional point when dividing up the duration, or when associating 'keyTimes', 'keySplines' and 'keyPoints' values."

## The problem

Web-platform-tests counts it. Of `M0,0 L100,0 Z M50,50 L150,50` in 5 seconds its `svg/animations/animateMotion-calcMode-discrete-path-curves.html` says: "5 points, dur=5s => each occupies 1s". By the text there are four, each for 1.25 seconds.

## A program

```html
<svg width="200" height="200">
  <rect width="10" height="10">
    <animateMotion calcMode="discrete" dur="5s" fill="freeze" path="M0,0 L100,0 Z M50,50 L150,50"/>
  </rect>
</svg>
```

At 2.6 seconds the rectangle is at the end of the closed subpath, (0, 0), by the test. By the text the third of the four values begins at 2.5 seconds, which is the same, and the last one at 3.75 seconds: at 3.5 seconds the text has (0, 0) where the test has (50, 50).

## What browsers do

Chromium 159 does what the test says. Firefox 162 leaves out the end of the closepath and has (50, 50) from 2.5 seconds on. WebKit 27.2 goes along the path at one speed. On Jan 1 2027 (`tests/operations/animation.js`, a discrete motion along M0,0 L100,0 Z M50,50 L150,50).

## What the transcription does

With `discrete` a moveto counts: `ThePointsOfADiscreteMotion` in `spec-data/svg-animations/2026-12-14/animations.notation`. With `linear` and `spline` it doesn't, as the text says.

## Known elsewhere

Not looked for.
