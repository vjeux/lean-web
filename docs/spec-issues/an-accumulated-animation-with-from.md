# What an accumulated animation from one value to another adds

**Section.** SMIL Animation (Recommendation of September 4 2001) 3.3.1, under "Controlling behavior of repeating animation - Cumulative animation", and 3.3.6.

## What the text says

"Let `ve` be the last value specified for the animation function (e.g., the "to" value, the last value in a "values" list, or the end of a "path"). Each iteration after the first adds in the computed offset: `f_i(t) = (ve * i) + f(t) ; i >= 1`".

Of an animation of `width` with `from="10px" to="20px" accumulate="sum" repeatCount="10"` the text says: "The rectangle will grow from 10 to 20 pixels in the first 5 seconds, and then from 20 to 30 in the next 5 seconds, and so on up to 110 pixels after 10 repeats."

## The problem

By the formula the second iteration goes from 20 + 10 = 30 to 40, and the last one ends at 20 · 9 + 20 = 200. The example adds the difference of the two values, 10, for each iteration. The same holds for the example with `additive="sum"`, "130 pixels wide after 10 repeats", and for the one of `top` in 3.3.6, `from="20" by="10"`, whose "second iteration starts at 30".

## A program

```html
<svg width="200" height="200">
  <rect width="20" height="20">
    <animate attributeName="width" dur="5s" from="10px" to="20px" accumulate="sum" repeatCount="10" fill="freeze"/>
  </rect>
</svg>
```

After 50 seconds the width is 200 by the formula, and 110 by the example.

## What browsers do

200 in Chromium 159, Firefox 162 and WebKit 27.2, on Jan 1 2027 (`tests/operations/smil.js`, 3.3.1, accumulate without a sum, and two more).

## What the transcription does

The formula: `AddMultipleTimes` in `spec-data/smil-animation/20010904/values.notation`.

## Known elsewhere

Not looked for.
