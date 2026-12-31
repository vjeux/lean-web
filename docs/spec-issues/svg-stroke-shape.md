# The shape of a stroke in SVG is twice as wide as `stroke-width`

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §13.5.7 Computing the shape of the stroke: its list, the dash positions, and the line join shape.

**What the text says, and the problem.** The numbers of steps are those of its lists.

1. **The width** (step 2.3.2.2). A dash has all points “which are within distance stroke-width of the point on the subpath”. A stroke has `stroke-width` across, so half of it on each side; the caps and joins of the same section have it so.
2. **The union** (step 2.3.2.7). “Set _shape_ to be the union of _shape_ and _stroke_.” Nothing is called _stroke_. The steps before it make _dash_.
3. **`pathLength`** (step 2.3.2.1, and step 1 of the dash positions). _scale_ is the author's length over the computed one, and the start and end of a dash are multiplied by it. With `pathLength="100"` on a line of 200, a dash of 10 would be 5 long; it is 20, for 10 of the author's 100 are a tenth of the line. The positions are in the author's units up to _pathlength_, so that is the length in the same units.
4. **Closed subpaths** (steps 2.3.2.3 to 2.3.2.7). Without dashes, `stroke-dasharray: none`, the whole subpath is one dash. It gets a cap at its start and one at its end, also when it is closed, and there is no join at the point where it closes, because the joins are those of the segments from the start up to the last. The property says that caps are “at the end of open subpaths” (§13.5.4).
5. **Joins without a miter** (step 11 of the line join shape). “If 1 / sin(_θ_ / 2) ≤ stroke-miterlimit, then return the line join region.” Only step 10, for `miter`, makes that region. For `bevel` there is none. Where the line goes back the way it came, _θ_ is 0 and the sine too, so the division has no value.
6. **A dash at the offset** (step 12 of the dash positions). The first dash is the one that _offset_ is in, and with an offset at its very end the step still makes a dash of no length for it, which gets caps: with `stroke-dasharray="2 2" stroke-dashoffset="2" stroke-linecap="square"` a point stands at the start of the line. In browsers it does so only when the dash itself has no length.
7. **Dashes that meet where a subpath is closed.** The last dash can end at the point where the first one begins, `M2 2H8V8H2z` with `stroke-dasharray="8 4" stroke-dashoffset="4"`. The steps give each its caps and no join. Browsers join them, unless it is one dash that covers the whole subpath: that has its two caps and no join.
8. **`pathLength="0"`, and a path without a length** (step 2.1.3.3). _scale_ is then 0, or a division by 0. §9.6.1 says what `pathLength="0"` means, "a scaling factor of infinity": a dash that is longer than 0 has no end, so it covers the whole line, as in browsers.

**A program.** On a page with this picture:

```html
<svg width=400 height=200>
  <line x1=10 y1=20 x2=70 y2=20 stroke=black stroke-width=10 />
  <line x1=0 y1=40 x2=200 y2=40 stroke=black stroke-width=10 stroke-dasharray=10 pathLength=100 />
  <rect x=20 y=80 width=40 height=40 fill=none stroke=black stroke-width=10 />
  <rect x=120 y=80 width=40 height=40 fill=none stroke=black stroke-width=10 stroke-dasharray=1000 />
  <polyline points="220,80 260,80 260,120" fill=none stroke=black stroke-width=20 stroke-linejoin=bevel />
</svg>
```

```js
const [wide, scaled, closed, dashed, bevel] = document.querySelector("svg").children;
const has = (shape, x, y) => shape.isPointInStroke(new DOMPoint(x, y));
console.log(has(wide, 40, 24.9), has(wide, 40, 25.1));
console.log([5, 15, 25, 35, 45].map((x) => has(scaled, x, 40)).join(" "));
console.log(has(closed, 16, 76), has(dashed, 116, 76));
console.log(has(bevel, 269, 71));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `true false`, `true true false false true`, `true false` and `false`. So a stroke has half of its width on each side, a dash of 10 in 100 is 20 of 200, a closed subpath without dashes has a join at its start, and one with a dash that covers it all has not. They were run on Dec 29 2026. For the points 5 to 8 these two and WebKit 27.2 draw the same in the cases of `tests/operations/strokes.js`, on Dec 31 2026.

**What the transcription does.** The generated steps say that (`spec-data/svg2/20261006/corrections.txt`, `svg-stroke-shape`); [DIFFERENCES.md](../../DIFFERENCES.md) lists them. HTML defines the strokes of a canvas in another way, by “trace a path”, and its text has none of this.

**Known elsewhere.** The newest draft has the same steps (read on Dec 29 2026). [w3c/svgwg#422](https://github.com/w3c/svgwg/issues/422) is about the bounding box of a stroke, and we found no issue about the steps themselves.
