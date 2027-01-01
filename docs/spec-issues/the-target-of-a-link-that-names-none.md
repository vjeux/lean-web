# SVG 2: `target.baseVal` of an `a` without the attribute

**In:** [SVG 2, 4.6.7](https://svgwg.org/svg2-draft/types.html#InterfaceSVGAnimatedString), "Interface SVGAnimatedString"; [16.2](https://svgwg.org/svg2-draft/linking.html#Links), "Links out of SVG content: the 'a' element".

## What the text says

On getting `baseVal` when the attribute isn't there: "Otherwise, if the reflected attribute has an initial value, then return it." The table of `target` has `_self` as its initial value. So `target.baseVal` of an `a` without the attribute is `"_self"`.

## What browsers do

It is the empty string in all three (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/sandwich.js`, asked on Jan 1 2027), as `target` of HTML's `a` is. SVG 2 declares the member with `[Reflect]`, which would give the empty string, too.

## What we do

The same as browsers. A link without a target is still followed as one with `_self`.

## What we suggest

Write "(none)" as the initial value, and say in words that a link without a target replaces the document that it is in.
