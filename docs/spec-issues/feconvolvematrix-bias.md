# `bias` is not multiplied by the opacity

**Section.** Filter Effects Module Level 1, 9.9 "Filter primitive feConvolveMatrix".

## What the text says

The formula adds "bias ⋅ ALPHA" to each color. Two paragraphs later: "After applying the `kernelMatrix` to the input image to yield a number and applying the `divisor`, the `bias` attribute is added to each component."

## The problem

The two say something else, and browsers do what the sentence says.

## A program

```html
<svg width="40" height="40">
  <filter id="f" x="0" y="0" width="40" height="40" filterUnits="userSpaceOnUse" color-interpolation-filters="sRGB">
    <feConvolveMatrix order="3 1" kernelMatrix="1 2 1" bias=".25"/></filter>
  <rect x="10" y="10" width="20" height="20" fill="#c86432" fill-opacity=".5" filter="url(#f)"/>
</svg>
```

Outside of the square the color has the opacity .25. By the formula it is a dark gray, 64 of 255. By the sentence it is white.

## What browsers do

White, in Chromium 159, Firefox 162 and WebKit 27.2; with `preserveAlpha="true"` the bias is added to the colors without their opacity (`tests/profiles/svg/filters-2`).

## What the transcription does

What the sentence says, as browsers.

## Known elsewhere

Not looked for.
