# `method="stretch"` draws a text on a path as `align`

**Section.** SVG 2, 11.8.2 "Attributes" of the `textPath` element.

## What the text says

"A value of `stretch` indicates that the typographic character outlines will be converted into paths, and then all end points and control points will be adjusted to be along the perpendicular vectors from the path, thereby stretching and possibly warping the glyphs."

## The problem

No browser does it.

## A program

```html
<svg width="120" height="60">
  <path id="c" d="M5 50Q50 -40 110 50" fill="none"/>
  <text font-size="20"><textPath href="#c" method="stretch">abcd</textPath></text>
</svg>
```

## What browsers do

The picture is the same as with `method="align"` in Chromium 159, Firefox 162 and WebKit 27.2, pixel for pixel (`tests/profiles/svg/svg2-text`).

## What the transcription does

`stretch` is drawn as `align`. The attribute has both values for scripts.

## Known elsewhere

Not looked for.
