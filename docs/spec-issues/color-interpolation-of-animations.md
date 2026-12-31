# SVG Animations and SVG 2: `color-interpolation` says how an animated color goes on, and no browser looks at it

**In:** [SVG Animations Level 2](https://svgwg.org/specs/animations/#AnimateElement), the `animate` element, and [SVG 2, 13.9](https://svgwg.org/svg2-draft/painting.html#ColorInterpolation), whose table names `animate` among the elements that the property applies to.

## What the text says

> The 'color-interpolation' property applies to color interpolations that result from animations using the 'animate' element.

So an animation of `fill` from `red` to `lime` with `color-interpolation="linearRGB"` has `rgb(188, 188, 0)` in its middle.

## What browsers do

All three give `rgb(128, 128, 0)`, as with `sRGB` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2). The page that asked is `tests/profiles/svg/animations`, its answer "color linearRGB".

## What we do

The same as browsers: an animated color goes through the sRGB space, whatever `color-interpolation` says.

## What we suggest

Leave the sentence out, and `animate` out of the property's "Applies to".
