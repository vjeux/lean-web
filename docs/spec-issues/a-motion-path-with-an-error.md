# SMIL Animation: a `path` with an error in it

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 4.3, "The animateMotion element".

## What the text says

"As noted in Animation function values, if any values (i.e., the argument-values for from, to, by or values attributes, or for the path attribute) are not legal, the animation will have no effect".

## The problem

SVG 2, 9.5.4, says of path data that what stands in front of an error counts. SVG Animations gives `path` the same syntax as `d` and says nothing of errors, so the two rules meet in `path="M0,0 L8,0 x"`: no motion, or one along the line.

## What browsers do

All three move along the line, 4 after half of the time (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/animation.js`, asked on Jan 1 2027).

## What we do

The same: path data are read by the rule of SVG 2 wherever they stand. A `path` without a single command that counts, as `path="x"`, has no effect.

## What we suggest

Let SVG Animations say that errors in `path` are handled as in `d`.
