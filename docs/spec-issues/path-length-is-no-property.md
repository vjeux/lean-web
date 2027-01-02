# SVG 2: the property `path-length`, which no browser has

**In:** [SVG 2](https://www.w3.org/TR/2026/CRD-SVG2-20261006/), §9.6.2.

## What the text says

`path-length` is a property, `none | <length> [0,∞]`, for `path` and the basic shapes, and “The SVG 'pathLength' attribute maps to the path-length CSS property as a presentation attribute.” So `path-length: 4px` scales dashes as `pathLength="4"` does, and `path-length: none` in a style takes the attribute back.

The table of presentation attributes in §6.6 doesn't have `pathLength`, and that of §9.6.1 gives it `<number>`, without a word about a property.

## What browsers do

None has the property: `path-length: 4px` in a style changes no dash, `path-length: none` leaves the attribute as it is, and `path-length="4"` is no attribute (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2 (Playwright's build 2413), asked on Jan 2 2027 with `tests/operations/styling.js`, `path-length`).

## What we do

As all three do: the attribute alone says how long the author's path is.

## What we suggest

Nothing but the row in §6.6, if the property stays: it is new, and browsers may still come to it. Our steps follow when one does.
