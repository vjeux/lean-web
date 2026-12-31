# A `clipPath` that clips itself is left out by the text, and only the reference by browsers

**Section.** SVG 2, 16.1.7 "Processing of URL references"; CSS Masking Module Level 1, 6.1 "The clipPath element".

## What the texts say

"URL references that directly or indirectly reference themselves are treated as invalid circular references", and an invalid reference in `clip-path` clips nothing. That can mean the element's reference to the `clipPath`, or only the one inside.

## A program

```html
<svg width="40" height="40">
  <clipPath id="c" clip-path="url(#c)"><rect width="25" height="40"/></clipPath>
  <rect width="40" height="40" fill="red" clip-path="url(#c)"/>
</svg>
```

## What browsers do

The rectangle is clipped at 25 in Chromium 159, Firefox 162 and WebKit 27.2; only the inner reference is ignored. A `mask` with a reference to itself is the same. (`tests/profiles/svg/masks`, "clipPath by itself", "by itself")

## What the transcription does

What browsers do.

