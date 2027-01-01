# SVG 2: `getCTM()` and `getScreenCTM()` of what is hidden or in no document

**In:** [SVG 2, 4.4.2](https://svgwg.org/svg2-draft/types.html#InterfaceSVGGraphicsElement), "Interface SVGGraphicsElement".

## What the text says

“If the current element is not in the document, then return null.” And for an element that isn't rendered, unless its style can't be resolved, the matrix “transforms the coordinate space of the current element (including its transform property)”.

## A program

```html
<svg width="40" height="20"><rect display="none" transform="scale(2)" width="2" height="2"/></svg>
<script>
const e = document.querySelector("rect"), { a, d } = e.getCTM();
e.remove();
console.log(a, d, e.getCTM());
</script>
```

By the text: `2 2 null`.

## What browsers do

All three log `1 1` and the matrix that changes nothing (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/svginterfaces.js`, asked on Jan 1 2027). The own `transform` of a shape, a text or an `image` with `display: none` doesn't count, and a `viewBox` around it does. Of a hidden group and of what is in one every `transform` counts in Chromium and WebKit, and none in Firefox. Of a shape that is hidden for its `systemLanguage` it counts only in Firefox. Of a child of `defs`, of a `symbol` or of a `clipPath` every `transform` counts in all three.

Web-platform-tests asks for none of it.

## What we do

As the text says.

## What we suggest

Say that the result is the matrix that changes nothing for an element in no document, if that can't be changed any longer.
