# A marker beside a segment without a length

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §9.4, path directionality, which §13.7.4 asks for markers with `orient="auto"`.

## What the text says

A segment without a length has the direction of the nearest one with a length: at its start that of the one before it, at its end that of the one behind it, and the other way when there is none on that side. Only when the whole path has no length do its segments point "in the same direction as the positive x-axis". In `M6 2h0V9` the first segment has no length, and the line goes down, so the marker at its start points down.

## The problem

In every engine such a segment points along the x-axis, whatever is beside it.

## A program

```html
<svg width="12" height="12">
  <marker id="m" orient="auto" markerWidth="4" markerHeight="4" markerUnits="userSpaceOnUse"><rect width="3" height="1" fill="blue"/></marker>
  <path d="M6 2h0V9" fill="none" stroke="red" marker-start="url(#m)"/>
</svg>
```

By the text the blue bar goes down from (6, 2). In the browsers it goes to the right.

## What browsers do

To the right in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026. A marker between two segments of which one has no length is turned half way between the other one and the x-axis (`tests/operations/markers.js`, markers at the ends and between the ends of twelve paths).

## What the transcription does

For markers a segment without a length has the direction of the x-axis: `TheDirectionForMarkersOf` in `spec-data/svg2/20261006/painting.notation`. For the caps of a stroke the text's rule stays, and there browsers do as it says.

## Known elsewhere

Not looked for.
