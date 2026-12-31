# No markers on `rect`, `circle` and `ellipse`

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §13.7.2, vertex markers.

## What the text says

"For all shapes, the path that must be used when calculating marker positions is the equivalent path." So `marker-mid` stands at the corners of a `rect`, and at the points of a `circle` where the arcs of its path meet.

## The problem

No engine draws markers on these three shapes. SVG 1.1 has a `marker` for "drawing arrowheads or polymarkers on a given ‘path’, ‘line’, ‘polyline’ or ‘polygon’ element" (§11.6.2).

## A program

```html
<svg width="12" height="12">
  <marker id="m" markerWidth="2" markerHeight="2" markerUnits="userSpaceOnUse"><rect width="2" height="2" fill="blue"/></marker>
  <rect x="2" y="2" width="6" height="6" fill="none" stroke="red" marker-start="url(#m)" marker-mid="url(#m)" marker-end="url(#m)"/>
</svg>
```

By the text a blue square stands at each of the four corners. In the browsers there is none.

## What browsers do

None on the three shapes in Chromium 159, Firefox 162 and WebKit 27.2, and all of them on a `line`, a `polygon` and a `polyline`, on Dec 31 2026 (`tests/operations/markers.js`, markers on a rect and the five after it).

## What the transcription does

None on the three shapes: `TheMarkersOnAShape` in `spec-data/svg2/20261006/painting.notation`.

## Known elsewhere

Not looked for.
