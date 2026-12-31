# A spot light whose exponent is 0 or less

**Section.** Filter Effects Module Level 1 (Working Draft of December 18 2018) 9.10 and 11.4, `specularExponent` of `feSpotLight`.

## What the text says

The color of the light is multiplied by `pow((-L.S), specularExponent)`, and nothing limits the exponent. With 0 it is 1 everywhere: the light has the same strength up to the edge of its cone. With a negative one it grows from the middle outwards.

## The problem

In every engine an exponent of 0 or less gives the picture of 1.

## A program

```html
<svg width="6" height="6">
  <filter id="f" filterUnits="userSpaceOnUse" x="0" y="0" width="6" height="6">
    <feDiffuseLighting><feSpotLight x="3" y="3" z="4" pointsAtX="3" pointsAtY="3" specularExponent="0"/></feDiffuseLighting></filter>
  <rect x="1" y="1" width="3" height="3" filter="url(#f)"/>
</svg>
```

## What browsers do

The same picture for `0`, `-3` and `1` in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/effects.js`, feSpotLight with 0, -3 and 1).

## What the transcription does

An exponent of 0 or less counts as 1: `TheExponentOfASpotLight` in `spec-data/filter-effects/20181218/primitives.notation`.

## Known elsewhere

Not looked for.
