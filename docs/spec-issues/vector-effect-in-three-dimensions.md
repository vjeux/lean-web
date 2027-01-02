# CSS Transforms 2: a stroke that doesn't scale, in a 3D rendering context

**In:** [CSS Transforms 2, 11](https://www.w3.org/TR/css-transforms-2/#svg-three-dimensional-functions), "SVG and 3D transform functions".

## What the text says

“If the vector-effect property is set to non-scaling-stroke and an object is within a 3D rendering context the property has no affect on stroking the object.”

## A program

```html
<svg width="8" height="2">
  <g style="transform-style: preserve-3d">
    <path d="M1 -1V3" stroke="red" stroke-width="1" vector-effect="non-scaling-stroke" style="transform: scale(3, 1) translateZ(1px)"/>
  </g>
</svg>
```

By the text the line is scaled with its stroke, and three pixels wide.

## What browsers do

In all three it is one pixel wide, with `transform-style: preserve-3d` and without (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027).

## What we do

The same as browsers: `TheVectorEffectsOf` in `spec-data/svg2/20261006/rendering.notation` asks for no context.

## What we suggest

Take the sentence out.
