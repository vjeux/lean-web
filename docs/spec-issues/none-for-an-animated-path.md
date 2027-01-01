# SVG 2: `none` is a value of `d`, and no browser animates from it

**In:** [SVG 2, 9.3.2](https://svgwg.org/svg2-draft/paths.html#TheDProperty).

## What the text says

"The value `none` indicates that there is no path data for the element", and two values whose commands don't have the same structure "must be interpolated using the discrete animation type".

So `from="none" to="M0,0 L2,3"` has no path for the first half of the time, and the line for the second.

## What browsers do

All three leave such an animation without an effect, and the path of the attribute `d` stays (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/attributes.js`, asked on Jan 1 2027). An empty `from` is taken: with `from=""` Chromium and Firefox do what the text says of `none`, and web-platform-tests asserts it (`svg/animations/animate-path-from-to-animation-empty-from.tentative.html`).

## What we do

The same as browsers: an animation of `d` with `none` among its values is in error.

## What we suggest

Say how `none` in the values of an animation is read.
