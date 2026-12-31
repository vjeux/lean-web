# The attributes of gradients and patterns take more than their tables say

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §14.2.2.1, §14.2.3.1 and §14.3.1.

## What the text says

The tables give `<length>` as the value of `x1`, `y1`, `x2`, `y2`, of `cx`, `cy`, `r`, `fx`, `fy`, `fr`, and of `x`, `y`, `width`, `height` of a `pattern`. In CSS a `<length>` is no percentage, and no number but 0.

## The problem

The initial values in the same tables are percentages: `0%`, `100%`, `50%`. And §8.11 speaks of the fractions and percentages of a box that these attributes are. By the tables alone both `x1="50%"` and `x1=".5"` would be wrong.

## A program

```html
<svg width="8" height="1">
  <linearGradient id="g" x1="50%" x2="1"><stop stop-color="red"/><stop offset="1" stop-color="blue"/></linearGradient>
  <rect width="8" height="1" fill="url(#g)"/>
</svg>
```

## What browsers do

The left half is red, and in the right one the red goes over to blue, in Chromium 159, Firefox 162 and WebKit 27.2, for percentages, numbers and lengths alike, on Dec 31 2026 (`tests/operations/effects.js`, a gradient by percentages, numbers, lengths; a pattern by percentages).

## What the transcription does

It reads a `<length>` of these tables as `<length-percentage> | <number>`, as the tables of `marker` and `line` have it: `TheGrammarOfAnAttribute` in `spec-data/svg2/20261006/document.notation`.

## Known elsewhere

Not looked for.
