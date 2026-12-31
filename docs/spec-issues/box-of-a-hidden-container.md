# The boxes of `defs` and of a hidden group

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §8.10, the example and the algorithm.

## What the text says

The table behind the example gives {0, 0, 0, 0} for the `defs` with the id `defs-1`, whose only child is a `rect`, and {10, 10, 100, 100} for the group `group-2`, which has `display: none` and a `rect` in it. The algorithm leaves out a child that "is not rendered". A child of `defs` is not rendered, and neither is a child of a hidden group.

## The problem

By the algorithm both boxes are empty, by the prose before it ("A call to getBBox on the element will return the same rectangle as if the element were rendered") none is, and the table has one of each.

## A program

```html
<svg><defs><rect x="2" y="2" width="4" height="4"/></defs><g display="none"><rect x="1" y="1" width="9" height="9"/></g><symbol><rect x="1" y="1" width="9" height="9"/></symbol></svg>
<script>for (const one of document.querySelector("svg").children) { const b = one.getBBox(); console.log(b.x, b.y, b.width, b.height); }</script>
```

By the table: `0 0 0 0` and `1 1 9 9`.

## What browsers do

Chromium 159 counts the children of all three. Firefox 162 and WebKit 27.2 count none, but WebKit has the box of the hidden `rect` itself; on Dec 31 2026 (`tests/operations/boxes.js`, the box of defs, of a hidden group, of a rect in it, of a symbol).

## What the transcription does

What the table says: a child is left out when it is hidden itself, or when its parent is a `defs`. `IsLeftOutOfTheBoxOf` in `spec-data/svg2/20261006/structure.notation`.

## Known elsewhere

Not looked for.
