# SMIL Animation: five numbers of the table of `keySplines`

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.2.3, "Animation function calculation modes", the table under the figure of four splines, from 10 to 20 in 4 seconds.

## What the text says

The values are called approximate. With `.5 0 .5 1` the value is 11.0 after 1 second and 19.0 after 3 seconds. With `0 .75 .25 1` it is 18.0, 19.3 and 19.8 after 1, 2 and 3 seconds.

## The problem

The curve that the text describes, a cubic Bézier curve from (0, 0) to (1, 1) whose value is taken where its first coordinate is the time, gives 11.06 and 18.94 in the first row, and 18.10, 19.41 and 19.89 in the second. Rounded to one decimal these are 11.1, 18.9, 18.1, 19.4 and 19.9, and none of the five is in the table. The other numbers of the table are those of the curve.

## What browsers do

All three have the numbers of the curve with the example's own attributes, `values="10;20" keyTimes="0;1"`: 11.0589 and 18.9411, and 18.1018, 19.4134 and 19.8865 (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/animation.js`, asked on Jan 1 2027).

## What we do

The curve.

## What we suggest

11.1, 18.9 and 18.1, 19.4, 19.9.
