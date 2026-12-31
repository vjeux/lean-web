# `getPointAtLength` of a path without data

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §4.4.3, `getPointAtLength`, step 1.

## What the text says

"If current element is a non-rendered element, and the UA is not able to compute the total length of the path, then throw an InvalidStateError." For an element that is rendered the steps go on to "the point on the path at distance _distance_".

## The problem

A path without data has no point. It is a rendered element, so step 1 doesn't throw, and there is nothing to return.

## A program

```html
<svg><path/></svg>
<script>
const path = document.querySelector("path");
console.log(path.getTotalLength());
try { path.getPointAtLength(1); } catch (e) { console.log(e.name); }
</script>
```

## What browsers do

`0` and `InvalidStateError` in Chromium 159, Firefox 162 and WebKit 27.2, whether the path is rendered or not, on Dec 31 2026 (`tests/operations/boxes.js`, a path without data).

## What the transcription does

Step 1 throws when there is no point on the path, and only then (`svg-point-of-an-empty-path` in `spec-data/svg2/20261006/corrections.txt`).

## Known elsewhere

Not looked for.
