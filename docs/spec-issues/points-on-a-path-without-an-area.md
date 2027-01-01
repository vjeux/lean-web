# Points on a path that `isPointInFill` leaves out

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §4.4.3, `isPointInFill`.

## What the text says

"Points on the path itself must be considered to be inside the path."

## The problem

For a point on a line that has nothing filled beside it, every engine says no. For others they say yes, and which ones follows no sentence of the text.

## A program

```html
<svg><line x1="2" y1="2" x2="8" y2="2"/><path d="M0 0H10V10H0zM0 5H10" fill-rule="evenodd"/></svg>
<script>
const [line, path] = document.querySelector("svg").children;
const has = (shape, x, y) => shape.isPointInFill(new DOMPoint(x, y));
console.log(has(line, 4, 2), has(line, 2, 2), has(path, 0, 5), has(path, 10, 5));
</script>
```

The text: `true true true true`.

## What browsers do

`false true false true` in Chromium 159, Firefox 162 and WebKit (Playwright's build 2413), which also agree in every one of the 21 paths that were tried on Dec 31 2026 (`tests/operations/strokes.js`, points on a line, points on "…" by nonzero and by evenodd). What fits all of them:

1. Count the lines of the path that go through the point and don't end there. An odd number: yes.
2. Otherwise count how often the path goes around the point by the lines to its left. For `evenodd` an odd number is yes, and an even one no.
3. For `nonzero` another number than 0 is yes. For 0, take away pairs of lines through the point, also of those that end there, with opposite directions: if any is left, yes, and otherwise no.

So with `evenodd` the point (0, 5) in the program is outside although the square is beside it. That all engines agree weighs less here than elsewhere, if they ask the same library, which nobody has looked up.

## What the transcription does

The three steps: `IsInsideOrBesideThePath` in `spec-data/svg2/20261006/geometry.notation`.

## Known elsewhere

Not looked for.
