# SVG 2: a drawing in an `image`

**In:** [SVG 2, 12.2 and 12.3](https://svgwg.org/svg2-draft/embedded.html#ImageElement), "Placement of the embedded content" and "The 'image' element"; [8.12](https://svgwg.org/svg2-draft/coords.html#SizingSVGInCSS), "Intrinsic sizing properties of SVG content".

## What the text says

1. “The object-fit and object-position affect the final position and size of the object”.
2. “The value on the root element of the referenced SVG determines whether the graphics are clipped to the image-rendering rectangle.”
3. “The value specified on the ‘image’ element determines whether the image-rendering rectangle is clipped to the positioning rectangle.”
4. The natural size comes from the `width` and `height` *properties* of the root, so also from a style.
5. Of a root without a `viewBox` it says nothing, so its contents would stay as large as they are when the `image` is larger than the drawing.

## What browsers do

Asked with `tests/operations/embedded.js` on Jan 1 2027 (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2):

1. `object-fit` and `object-position` do nothing, in all three.
2. What goes beyond the image-rendering rectangle is cut off, whatever the root's `overflow` is, in all three.
3. With `overflow: visible` on the `image` and a `preserveAspectRatio` with `slice`, a drawing is cut off at the positioning rectangle in Firefox and WebKit, and Chromium doesn't slice it. A picture of dots is cut off in Chromium and WebKit, and only Firefox shows what the text asks for.
4. A size in a style of the root doesn't count, only that of the attributes, in all three. A drawing of 4 by 2 by its style fills an `image` of 4 by 4 like one without a size.
5. A root without a `viewBox` is enlarged as if it had one of its own size, in all three. Web-platform-tests asserts it (`svg/linking/reftests/svgview-unspecified-synthesized-viewbox.html`).

## What we do

For 2, 4 and 5 what all three do: without them a drawing that every page has in an `image` would look otherwise. For 1 and 3 what the text says, since the picture that it asks for is clear and web-platform-tests is silent.

Steps: `TheClipsOfAnImage` and `TheImageOf` in `spec-data/svg2/20261006/painting.notation`, `ThePixelsOrTheValueOf` and `TheViewBoxThatCounts` in `document.notation`, `PlacedByObjectFit` in `painting-parts.notation`.

## What we suggest

Say that a root without a `viewBox` has one of its natural size while it is shown as an image, that its viewport always cuts it off, and take `object-fit` and `object-position` out of SVG or have tests for them.
