# `refX="center"` is 0, and not the middle of the marker

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §13.7.1, the attributes `refX` and `refY` of `marker`; §5.6 for `symbol`.

## What the text says

"The keyword values must evaluate to the following percentages": `left` and `top` are 0%, `center` is 50%, `right` and `bottom` are 100%, each of the width or the height of the `viewBox`. With `viewBox="0 0 4 4"`, `refX="center"` is 2.

## The problem

No engine has the keywords. They take the attribute for wrong, and so its initial value, which is 0.

## A program

```html
<svg width="12" height="12">
  <marker id="m" viewBox="0 0 4 4" markerWidth="4" markerHeight="4" refX="center" overflow="visible">
    <rect x="-1" y="-1" width="2" height="2" fill="blue"/></marker>
  <path d="M7 7H8" fill="none" stroke="red" marker-start="url(#m)"/>
</svg>
```

By the text the square is two units further to the left than without `refX`. In the browsers it stands where it stands without `refX`.

## What browsers do

The same in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/markers.js`, a marker with refX="center" and refX="left"; `paints.js`, markers with center).

## What the transcription does

A keyword is 0, as in all browsers, for `symbol` too: `TheReferenceCoordinateOf` in `spec-data/svg2/20261006/structure.notation`.

## Known elsewhere

Not looked for.
