# SVG 2: `overflow` of a `foreignObject` is in a table and not in the style sheet

**In:** [SVG 2](https://www.w3.org/TR/2026/CRD-SVG2-20261006/), §3.11 and §6.8.

## What the text says

The table of §3.11 has for `foreignObject` in the column “ua stylesheet” the value `hidden`. The style sheet of §6.8, which “must be applied in all SVG user agents”, has `svg:not(:root), image, marker, pattern, symbol { overflow: hidden; }`, without `foreignObject`.

## What browsers do

`overflow` of a `foreignObject` computes to `hidden` in all three (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2 (Playwright's build 2413); `tests/operations/styling.js`, asked on Jan 2 2027).

## What we do

As the table says, by a rule of its own beside the sheet of §6.8.

## What we suggest

Add `foreignObject` to the selector in §6.8.
