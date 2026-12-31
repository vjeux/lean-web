# `refX` and `refY` on a `symbol` do nothing

**Section.** SVG 2, 5.4.1 "Attributes" of the `symbol` element.

## What the text says

"The `refX` and `refY` attributes define the reference point of the symbol which is to be placed exactly at the symbol's x,y positioning coordinate."

## The problem

No browser has done it. They have both attributes on `marker` only.

## A program

```html
<svg width="40" height="40">
  <symbol id="s" refX="10" refY="10" style="overflow: visible"><rect width="20" height="20" fill="red"/></symbol>
  <use href="#s" x="10" y="10"/>
</svg>
```

The text: a square from 0 to 20. Browsers: one from 10 to 30.

## What browsers do

The same as without the attributes in Chromium 159, Firefox 162 and WebKit 27.2, with a `viewBox` and without one, with numbers and with `center` (`tests/profiles/svg/svg2-behavior` and `svg2-text`).

## What the transcription does

What browsers do.

## Known elsewhere

SVG 2 says that the attributes are new on `symbol`.
