# CSS Transforms 2 and SVG 2: the matrix and the box of a shape in a 3D rendering context

**In:** [CSS Transforms 2, 4.1.4](https://www.w3.org/TR/css-transforms-2/#accumulated-3d-transformation-matrix-computation), "Accumulated 3D Transformation Matrix Computation"; [SVG 2, 4.4.2](https://svgwg.org/svg2-draft/types.html#InterfaceSVGGraphicsElement), "Interface SVGGraphicsElement".

## What the text says

“The final value of the transform used to render an element in a 3D rendering context is computed by accumulating an accumulated 3D transformation matrix”, and `getCTM()` gives the matrix from the element to its viewport. So a turn that the parent undoes in space is undone.

## A program

```html
<svg width="8" height="4">
  <g style="transform: rotateX(60deg); transform-style: preserve-3d"><rect width="2" height="2" style="transform: rotateX(-60deg)"/></g>
</svg>
<script>console.log(document.querySelector("rect").getCTM().d)</script>
```

By the text: `1`.

## What browsers do

All three log `0.25`, half of a half, as without `preserve-3d` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027). The box that `getBBox()` gives of a group around both is half a pixel high in all three, too. What is drawn differs: Firefox shows the shape at its full height, as the text says, and the two others a quarter of it.

## What we do

For a script, the matrix of each element is put into the plane by itself, as in all three: `TheTransformPropertyAsAMatrix` in `spec-data/svg2/20261006/document.notation`. What is drawn follows the text.

## What we suggest

Say in SVG 2 that `getCTM()`, `getScreenCTM()` and `getBBox()` don't know of three dimensions.
