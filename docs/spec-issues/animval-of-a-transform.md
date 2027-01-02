# CSS Transforms 1: `animVal` of a transform doesn't have what a style sheet says

**In:** [CSS Transforms 1, 7.5](https://www.w3.org/TR/css-transforms-1/#transform-attribute-dom), "SVG DOM interface for the transform attribute".

## What the text says

“`animVal` represents the computed style of the transform property. Therefore it includes all applied CSS3 Transitions, CSS3 Animations or SVG Animations if any of those are underway.”

## A program

```html
<svg><rect transform="translate(1)" style="transform: scale(2) scale(3)"/></svg>
<script>
const { baseVal, animVal } = document.querySelector("rect").transform;
console.log(baseVal.numberOfItems, animVal.numberOfItems, animVal.getItem(0).type);
</script>
```

By the text: `1 2 3`.

## What browsers do

All three log `1 1 2`: both lists have what the attribute says, and nothing of the style (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027). Without the attribute both are empty. An `animateTransform` is in `animVal` in all three.

SVG 2 says a third thing, that both are the same ([animval-shows-the-animation](animval-shows-the-animation.md)).

## What we do

The same as browsers: `TheShownValueOf` in `spec-data/svg2/20261006/reflecting.notation`.

## What we suggest

Say that `animVal` has the value of the attribute with the animations of SVG.
