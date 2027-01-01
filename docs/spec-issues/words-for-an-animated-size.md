# SVG Animations: the keywords `initial`, `unset`, `auto` between two sizes

**In:** [SVG Animations 2](https://svgwg.org/specs/animations/), `ValueAttributes`, with [SVG 2, 7](https://svgwg.org/svg2-draft/geometry.html) and [CSS Cascading 5](https://www.w3.org/TR/css-cascade-5/), 7.3.

## What the text says

A value of `from`, `to`, `by` or `values` is one that the animated attribute can have. `width`, `x`, `r` and the other geometry properties are presentation attributes of SVG 2, and as every CSS property they can be `inherit`, `initial` and `unset`. `width`, `height`, `rx` and `ry` can be `auto`, and CSS Sizing adds words as `min-content`.

`initial` of `x` is 0. So this rectangle should be at 2 after one second, as with `from="0"`:

```svg
<rect x="1" width="3" height="3"><animate attributeName="x" from="initial" to="8" dur="4s"/></rect>
```

For a word without a number, as `auto`, the animation would change from one value to the other at the half of its duration.

## What browsers do

All three leave the whole animation without an effect, for `x`, `width`, `r` and `ry`, and with `initial`, `unset`, `auto` and `min-content` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/attributes.js`, asked on Jan 1 2027). Chromium takes `inherit`, the others don't ([docs/disagreements.md](../disagreements.md)). Of `d` the same holds for `none` ([none-for-an-animated-path](none-for-an-animated-path.md)).

For `fill`, `stroke-width` and the other properties that are no geometry properties, Firefox takes all keywords of CSS Cascading.

## What we do

An animation of a geometry property or of `d` with such a word among its values has no effect, as in all three. `inherit` counts, as the text says. `set` takes each word, since it goes from no value to another one; Chromium and WebKit do so too. For other properties the keywords count as the text says.

## What we suggest

Say for which attributes the keywords of CSS count in `from`, `to`, `by` and `values`, and that an animation from or to `auto` has no effect.
