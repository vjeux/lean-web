# SVG Animations: what `x` is animated from when a style sets it, too

**In:** [SVG Animations](https://svgwg.org/specs/animations/), "Animation using the SVG DOM"; [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.5, "The animation sandwich model"; [SVG 2, 7](https://svgwg.org/svg2-draft/geometry.html), "Geometry Properties".

## What the text says

An animation goes from the base value of an attribute or property, and for a property SMIL Animation reads it with `getComputedStyle()`. In SVG 2 `x`, `y`, `width`, `height`, `cx`, `cy`, `r`, `rx` and `ry` are properties, and the attributes with these names are presentation attributes. So in `<rect width="2" style="width: 9px"><animate attributeName="width" by="4" dur="4s"/></rect>` the base value is 9.

## What browsers do

They go from the attribute: the width is 3 after one second and 5 after three, and 9 when the animation is over. Without the attribute they go from 0, whatever the style says, so also where the style is the only one that gives a length, and where nobody does. This holds for the nine properties on `rect`, `circle`, `ellipse` and `image` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/sandwich.js`, asked on Jan 1 2027). An attribute that is wrong, as `x="q"`, counts as if it weren't there.

`stroke-width`, `fill` and the others that were properties in SVG 1.1 already go from their computed value in all three.

Firefox takes the attribute for `d` and `transform`, too. Chromium and WebKit show the style's value for these two while the animation runs.

## What we do

The same as browsers: an animation of one of the nine goes from the attribute, or from 0 where there is none that counts. The value that the animation gives stands above the style, as the animated value of a property.

## What we suggest

Let SVG Animations say that the base value of a geometry property is that of its presentation attribute, and 0 without one.
