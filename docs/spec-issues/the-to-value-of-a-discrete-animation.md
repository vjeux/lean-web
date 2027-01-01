# SMIL Animation: a discrete animation with `to` alone

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.2.3, "Animation function calculation modes"; [SVG Animations](https://svgwg.org/specs/animations/), "Attributes that define animation values over time".

## What the text says

SMIL Animation: "a discrete to animation will simply set the "to" value for the simple duration". SVG Animations says that "the behavior of discrete to-animation in SVG deviates from the definition in SMIL Animation": the underlying value counts for the first half of the simple duration, and `to` for the second.

## What browsers do

`x="1"` with `<animate attributeName="x" to="5" calcMode="discrete" dur="4s"/>` is 1 until 2 seconds, and then 5, in all three (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/animation.js`, asked on Jan 1 2027).

## What we do

What SVG Animations says, as browsers do.

## What we suggest

Nothing: the later text says itself where it differs.
