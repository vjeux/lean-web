# SVG 2: a part of a raster image by its fragment identifier

**In:** [SVG 2, 12.3](https://svgwg.org/svg2-draft/embedded.html#ImageElement), "The 'image' element".

## What the text says

“To crop to a specific section of a raster image, authors can use Basic media fragments identifiers”, as `picture.png#xywh=0,0,10,10`, which “may affect the intrinsic dimensions and/or intrinsic aspect ratio of the image”.

## What browsers do

All three show the whole picture (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/embedded.js`, a part of dots and the box of a part of dots, asked on Jan 1 2027). Of a drawing Firefox shows the part ([svg-fragment-identifiers](svg-fragment-identifiers.md)).

Web-platform-tests asks for no part of a raster image in an `image` of SVG.

## What we do

The same as all three: the fragment identifier of a raster image says nothing. `ShowTheViewOfAnEmbeddedImage` in `spec-data/svg2/20261006/painting.notation`.

## What we suggest

Take the sentence out, or move it to the text that says how HTML's `img` shows such a part.
