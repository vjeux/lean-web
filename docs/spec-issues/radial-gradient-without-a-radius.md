# A radial gradient whose circle has no radius

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §14.2.3.1 and §14.2.3.2.

## What the text says

The notes of §14.2.3.2: "If the start circle fully overlaps with the end circle, no gradient is drawn. The area stays untouched (transparent black)." With `r="0"` and the initial `fr` of 0 the two circles are the same point. Of `r="0"` itself the text says nothing.

SVG 1.1 does (§13.2.3): "A value of zero will cause the area to be painted as a single color using the color and opacity of the last gradient stop."

## The problem

By the notes nothing is drawn, and browsers still do what SVG 1.1 says.

## A program

```html
<svg width="6" height="2">
  <radialGradient id="p" r="0"><stop stop-color="red"/><stop offset="1" stop-color="blue"/></radialGradient>
  <rect width="6" height="2" fill="url(#p)"/>
</svg>
```

## What browsers do

The last color, blue, in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/paints.js`, a radial gradient without a radius).

## What the transcription does

The last color: `TheColorOfARadialGradientAt` in `spec-data/svg2/20261006/painting.notation`.

## Known elsewhere

Not looked for.
