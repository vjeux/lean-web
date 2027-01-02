# SVG 2: percentages of `rx` and `ry` of a rectangle

**In:** [SVG 2](https://www.w3.org/TR/2026/CRD-SVG2-20261006/), §7.4, §7.5 and §10.2.

## What the text says

The tables of `rx` and `ry` say “refer to the width of the current SVG viewport” and “refer to the height of the current SVG viewport”. The steps of §10.2 say “resolving percentages against the used width of the rectangle” for `rx`, and against its used height for `ry`.

In a drawing of 100 by 50, `<rect width="20" height="20" rx="10%"/>` has a radius of 10 by the tables, and of 2 by the steps.

## What browsers do

All three have a radius of 10: `getTotalLength()` gives the same as with `rx="10"`, 62.4 in Chromium and 62.8 in Firefox and WebKit (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2 (Playwright's build 2413); `tests/operations/styling.js`, asked on Jan 2 2027). With `ry="10%"` it is that of `ry="5"`.

## What we do

As the tables say; the three steps are corrected in `spec-data/svg2/20261006/corrections.txt`.

## What we suggest

Write “the width of the current SVG viewport” and “the height of the current SVG viewport” in §10.2, or the sizes of the rectangle in the tables, as CSS does for `border-radius`.
