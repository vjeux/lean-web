# SVG 2: the box and the matrix that a script gets of a `use` with a place

**In:** [SVG 2, 5.5.2](https://svgwg.org/svg2-draft/struct.html#UseLayout), "Layout of re-used graphics"; [8.10](https://svgwg.org/svg2-draft/coords.html#BoundingBoxes), "Bounding boxes"; [4.4.2](https://svgwg.org/svg2-draft/types.html#InterfaceSVGGraphicsElement), "Interface SVGGraphicsElement".

## What the text says

“The x and y properties define an additional transformation (translate(x,y), where x and y represent the computed value of the corresponding property) to be applied to the ‘use’ element, after any transformations specified with other properties (i.e., appended to the right-side of the transformation list).” So the user coordinate system of a `use` begins at its place, and its bounding box is “the tightest fitting rectangle aligned with the axes of that element's user coordinate system”.

## A program

```html
<svg width="8" height="2"><defs><rect id="r" x="1" width="4" height="2"/></defs><use href="#r" x="2"/></svg>
<script>
const use = document.querySelector("use");
console.log(use.getBBox().x, use.getCTM().e);
</script>
```

By the text: `1 2`.

## What browsers do

All three log `3 0` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027): for a script the place isn't in the system of the `use`. What is drawn has it there: a mask, a filter and a clip in user units begin at the place, as the text says.

Web-platform-tests asks for none of it.

## What we do

As the text in what is drawn, and as browsers in the two methods: `SVGGraphicsElement.getBBox` and `TheMatrixOfAViewportsContent` in `spec-data/svg2/20261006/`.

## What we suggest

Say that `getBBox()`, `getCTM()` and `getScreenCTM()` of a `use` leave out the translation by `x` and `y`.
