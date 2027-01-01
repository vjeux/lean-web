# SMIL Animation: `endElementAt()` with a negative offset, and what the methods give

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 6.2, "Supported interfaces"; [SVG Animations](https://svgwg.org/specs/animations/), "Interface SVGAnimationElement".

## What the text says

Of the offset of `endElementAt`: "The offset in seconds at which to end the element. Must be >= 0." And the four methods have the type `boolean`.

## The problem

Nothing says what a negative offset does. `beginElementAt` has the same words without that condition. SVG Animations declares the four methods with `undefined` and doesn't repeat the condition, and its words point to SMIL Animation for the meaning.

## What browsers do

`endElementAt(-1)` raises nothing in any of the three. 2 seconds after the begin of an animation from 0 to 8 in 4 seconds that is frozen, it ends the element with the value that it had 1 second ago, 2, in Firefox 162.0.2 and Chromium 159.0.8154.112 at once and in WebKit 27.2 when the clock moves (`tests/operations/animation.js`, asked on Jan 1 2027). All four methods give `undefined`.

## What we do

The same: an offset can have any value, and the methods give `undefined`.

## What we suggest

Leave out "Must be >= 0", and say what a time in the past does.
