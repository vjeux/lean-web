# SVG 2: a number for a length inside of a function

**In:** [SVG 2](https://www.w3.org/TR/2026/CRD-SVG2-20261006/), §4.2, steps of “parsing a presentation attribute”.

## What the text says

“Replace all instances of `<length>` in _grammar_ with [`<length> | <number>`].” The grammar is “given in the attribute definition table's Value column”. For `clip-path`, `filter`, `mask` and `transform-origin` that column names types of other texts, as `<basic-shape>` and `<filter-value-list>`. Whether a `<length>` inside of such a type is an instance “in” the grammar isn't said, nor inside of a function.

## What browsers do

All three take numbers there, too: `clip-path="circle(1)"`, `clip-path="inset(1 2)"`, `clip-path="polygon(0 0, 1 1, 0 1)"`, `filter="drop-shadow(1 1 red)"`, `transform-origin="1 2"` and `mask="url(#a) 1 1"` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2 (Playwright's build 2413); `tests/operations/styling.js`, asked on Jan 2 2027, but for the last four, which a page asked that is not in the suite). Firefox and WebKit take `filter="blur(1)"`, and WebKit alone `filter="hue-rotate(90)"`.

## What we do

A number counts as a length of pixels, or as an angle of degrees, wherever a `<length>`, a `<length-percentage>` or an `<angle>` stands in the types of the grammar, inside of functions, too.

## What we suggest

Say that the types which the grammar names are meant as well.
