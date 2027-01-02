# CSS Transforms 1: the reference box of a `clipPath`, a gradient and a pattern

**In:** [CSS Transforms 1, 6](https://www.w3.org/TR/css-transforms-1/#transform-box), "Transform reference box: the transform-box property".

## What the text says

“For the SVG clipPath element, the reference box gets defined by the `clipPathUnits` attribute”. With `objectBoundingBox` it is the box of the element that is clipped, so a percentage in the `transform` of such a `clipPath` is one of that box.

## A program

```html
<svg width="8" height="2">
  <clipPath id="c" clipPathUnits="objectBoundingBox" style="transform: translate(25%)"><rect width=".5" height="1"/></clipPath>
  <rect width="4" height="2" clip-path="url(#c)"/>
</svg>
```

The box is 4 wide, so by the text the clip is moved by 1, and the second and the third pixel of a row are black.

## What browsers do

In all three the third and the fourth one are black: the clip is moved by 2, a quarter of the `svg` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027). `transform-box: fill-box` changes something in Chromium alone.

The text says the same of gradients with `gradientUnits` and of patterns with `patternUnits`. In the units of a box a percentage is one of the viewport in Chromium and Firefox too, and WebKit applies no style to either, so it has no percentages there.

## What we do

Of a `clipPath` the reference box is that of the nearest viewport in both units, as in all three. Of a gradient and a pattern it is what the text says, since the three don't do the same. `TheReferenceBoxOfAClipPath` and the two in front of it in `spec-data/css-transforms/20190214/reference-box.notation`.

## What we suggest

Take the sentences out, as `transform-box` has the value `view-box` from the beginning.
