# CSS Transforms 2: three-dimensional functions on a `clipPath`

**In:** [CSS Transforms 2, 11](https://www.w3.org/TR/css-transforms-2/#svg-three-dimensional-functions), "SVG and 3D transform functions".

## What the text says

“Three-dimensional transform functions and the properties perspective, perspective-origin, transform-style and backface-visibility can not be used for the elements: `clipPath`, `linearGradient`, `radialGradient` and `pattern`. If a transform list includes a three-dimensional transform function, the complete transform list must be ignored. The values of every previously named property must be ignored.”

## A program

```html
<svg width="8" height="2">
  <clipPath id="c" style="transform: translate3d(1px, 0, 0)"><rect width="2" height="2"/></clipPath>
  <rect width="8" height="2" clip-path="url(#c)"/>
</svg>
```

By the text the first two pixels of each row are black.

## What browsers do

In all three they are the second and the third one, so the function counts (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027). On a gradient and on a pattern Chromium and Firefox apply it too. WebKit applies no style to either, so nothing is there to ignore. `perspective` on a `clipPath` or a `pattern` does nothing in any of the three, as the text says.

## What we do

It counts on a `clipPath`, as in all three. On a gradient and on a pattern the list is ignored, as the text says. `IsIgnoredWithThreeDimensions` in `spec-data/css-transforms-2/20211109/matrices.notation`.

## What we suggest

Take `clipPath` out of the sentence, or ask the two engines what they would change.
