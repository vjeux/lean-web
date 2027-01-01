# SVG 2: `animVal` is the same as `baseVal`, and every browser shows the animation there

**In:** [SVG 2](https://svgwg.org/svg2-draft/types.html), 4.6 and its appendix of changes (the revision of Oct 6 2026), with SVG Animations Level 2.

## What the text says

The appendix of changes says "`animVal` IDL attributes on all interfaces now alias `baseVal`", and the steps of 4.6 give both the same value: "The `baseVal` and `animVal` IDL attributes both represent the current non-animated value of the reflected attribute".

So while this line is animated, `x1.animVal.value` stays 1:

```html
<svg><line x1="1" y2="4"><animate attributeName="x1" from="0" to="8" dur="4s"/></line></svg>
```

## What browsers do

All three show the animated value, 2 after a second (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2, Playwright's build 2413; `tests/operations/attributes.js`, asked on Jan 1 2027). They do so for lengths, lists, points, numbers, angles, words, rectangles and transforms.

Web-platform-tests asserts it: 165 files of `svg/` read `animVal`, and `svg/animations/animVal-basics.html` expects 150 in the middle of an animation from 200 to 100.

## What we do

The same as browsers. `baseVal` follows the steps of the text. `animVal` has the value with its animations, by `TheShownValueOf` and `TheValueOfThePart` in `spec-data/svg2/20261006/reflecting.notation` and the corrections `animval-shows-the-animation`. Where nothing is animated, both are the same.

## What we suggest

Take the sentence out of the appendix, and let the steps for `animVal` return the presentation value of SMIL Animation.
