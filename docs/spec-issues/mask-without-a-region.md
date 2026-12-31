# A `mask` that says nothing of its region

**Section.** CSS Masking Module Level 1 (Candidate Recommendation Draft of August 5 2021) 9.1, `x`, `y`, `width` and `height` of `mask`.

## What the text says

Of each of the four attributes, here of `x`: "If the attribute is not specified but at least one of the attributes `y`, `width` or `height` are specified, the effect is as if a value of -10% were specified." The sizes have 120% in the same way. For a `mask` with none of the four the text says nothing, so by its words such a mask has no region.

## The problem

Every engine takes -10% and 120% also when none of the four is there.

## A program

```html
<svg width="10" height="10">
  <mask id="m"><rect width="10" height="10" fill="white"/></mask>
  <rect x="2.5" y="2.5" width="5" height="5" fill="red" stroke="red" stroke-width="5" mask="url(#m)"/>
</svg>
```

The square with its stroke is 10 by 10. In the browsers 6 by 6 of it are there: the box of 5 by 5, and a tenth of it on each side.

## What browsers do

The same in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/effects.js`, a mask without a region, on a box).

## What the transcription does

The four have these initial values, whatever the others say: `TheInitialValueOfAMaskingAttribute` in `spec-data/css-masking/20210805/masking.notation`.

## Known elsewhere

Not looked for.
