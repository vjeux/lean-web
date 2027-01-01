# A second `z` right behind the first one

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §9.3.4 and §13.5.4.

## What the text says

"If a "closepath" is followed immediately by any other command, then the next subpath must start at the same initial point as the current subpath." In `M3 3H7V7zz` the second `z` is such a command. It closes a subpath of one point, which has no length, and §13.5.4 gives a subpath without a length its caps, "whether open or closed": with `stroke-linecap="square"` a square around (3, 3).

## The problem

No engine draws that square.

## A program

```html
<svg width="12" height="12">
  <path d="M3 3H7V7zz" fill="none" stroke="red" stroke-width="2" stroke-linecap="square" stroke-linejoin="bevel"/>
</svg>
```

By the text the corner at the top left is full, for the square covers what the bevel cuts off. In the browsers it is cut off. With `M3 3zz` alone there is one square in both, of the first subpath.

## What browsers do

No square for the second `z` in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/strokes.js`, closed twice). For markers the second `z` is a vertex in all three, as the text has it (`markers.js`, markers where "M3 3h5v5zz" is closed).

## What the transcription does

A stroke leaves out a subpath that is nothing but a second `z`: `WithoutSecondClosepaths` in `spec-data/svg2/20261006/shapes.notation`. The path keeps it.

## Known elsewhere

Not looked for.
