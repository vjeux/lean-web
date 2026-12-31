# `feMorphology` with one radius of 0 or less

**Section.** Filter Effects Module Level 1 (Working Draft of December 18 2018) 9.17, `radius`.

## What the text says

"A negative or zero value disables the effect of the given filter primitive (i.e., the result is the filter input image)."

## The problem

`radius` has two numbers. `radius="1 0"` has a zero, so by the sentence it does nothing, and in browsers it widens the picture in one direction.

## A program

```html
<svg width="6" height="6">
  <filter id="f" filterUnits="userSpaceOnUse" x="0" y="0" width="6" height="6"><feMorphology operator="dilate" radius="1 0"/></filter>
  <rect x="1" y="1" width="3" height="3" fill="green" filter="url(#f)"/>
</svg>
```

By the text a square of 3 by 3. In the browsers 5 by 3.

## What browsers do

One radius of 0 or less counts as 0, and the other one has its effect; with both of them 0 or less the picture goes through: Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/effects.js`, feMorphology dilate and erode with ten pairs of radii).

## What the transcription does

The same: `IsAMorphologyDisabled` in `spec-data/filter-effects/20181218/primitives.notation`.

## Known elsewhere

Not looked for.
