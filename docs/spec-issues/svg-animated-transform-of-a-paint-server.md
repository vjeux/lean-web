# CSS Transforms 1: `attributeName="transform"` on a gradient and a pattern

**In:** [CSS Transforms 1, 8.3](https://www.w3.org/TR/css-transforms-1/#svg-attribute-name), "The SVG 1.1 attributeName attribute".

## What the text says

“For the presentation attributes `gradientTransform` and `patternTransform` it will also be possible to use the value transform. The same transform property will get animated.”

## A program

```html
<svg width="8" height="2">
  <linearGradient id="g" gradientUnits="userSpaceOnUse" x2="4"><animateTransform attributeName="transform" type="translate" values="4;4" dur="9s"/><stop offset=".5" stop-color="red"/><stop offset=".5" stop-color="blue"/></linearGradient>
  <rect width="8" height="2" fill="url(#g)"/>
</svg>
```

By the text, the left six of eight pixels are red.

## What browsers do

The left two are red in all three, as without the animation (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027, “a gradient with transform animated” and “a pattern with transform animated”). With `attributeName="gradientTransform"` and `patternTransform` the animation counts in all three.

## What we do

The same as browsers: the name of the attribute has to be the one that the element has, `TheTransformAttributeOf` in `spec-data/svg2/20261006/painting.notation`.

## What we suggest

Take the two sentences out.
