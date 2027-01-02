# CSS Transforms 2: the presentation attributes that it introduces

**In:** [CSS Transforms 2, 17](https://www.w3.org/TR/css-transforms-2/#svg-transform), "The SVG transform Attribute", and [18.1](https://www.w3.org/TR/css-transforms-2/#svg-animate-element), "The animate and set element".

## What the text says

“This specification will also introduce the new presentation attributes transform-origin, perspective, perspective-origin, transform-style and backface-visibility.” And they can be animated.

## A program

```html
<svg><rect perspective="4px" transform-style="preserve-3d" backface-visibility="hidden" transform-origin="1 1"/></svg>
<script>
const s = getComputedStyle(document.querySelector("rect"));
console.log(s.perspective, s.transformStyle, s.backfaceVisibility, s.transformOrigin);
</script>
```

By the text: `4px preserve-3d hidden 1px 1px`.

## What browsers do

All three log `none flat visible 1px 1px` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; asked on Jan 2 2027, what is drawn of it with `tests/operations/transforms.js`): only `transform-origin` is a presentation attribute. A `set` of one of the four others does nothing in any of them.

SVG 2, which is newer, has `transform-origin` in its list of presentation attributes and none of the others ([6.6](https://svgwg.org/svg2-draft/styling.html#PresentationAttributes)).

## What we do

The same as browsers, by the table of SVG 2.

## What we suggest

Leave the list to SVG 2.
