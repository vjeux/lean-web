# CSS Transforms 1: an animation of `transform-origin` by an element of SVG

**In:** [CSS Transforms 1, 8.1](https://www.w3.org/TR/css-transforms-1/#svg-animate-element), "The animate and set element".

## What the text says

“The introduced presentation attributes transform, `patternTransform`, `gradientTransform` and transform-origin are animatable.”

## A program

```html
<svg width="8" height="2">
  <rect width="2" height="2" transform="scale(2)"><set attributeName="transform-origin" to="-2px 0px" begin="0s"/></rect>
</svg>
<script>
console.log(getComputedStyle(document.querySelector("rect")).transformOrigin);
</script>
```

By the text: `-2px 0px`, and the square begins at the third pixel.

## What browsers do

All three log `0px 0px`, and the square begins at the first pixel (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027). Neither `set` nor `animate` does anything, with units or without. They don't animate `transform-box` either, which the text doesn't ask for; `opacity` beside it is animated.

Web-platform-tests asks for none of it.

## What we do

The same as browsers: `IsAPropertyAnimatable` in `spec-data/svg-animations/2026-12-14/animations.notation`.

## What we suggest

Take `transform-origin` out of the sentence, or keep it if the engines want to follow.
