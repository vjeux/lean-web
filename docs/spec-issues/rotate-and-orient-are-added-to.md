# SVG 2: `rotate` and `orient` can't be added to, and every browser adds

**In:** [SVG 2](https://svgwg.org/svg2-draft/), 11.2.1 (`rotate` of a text) and 13.7.1 (`orient` of a marker), and [SVG Animations Level 2](https://svgwg.org/specs/animations/#AnimationAttributesAndProperties).

## What the text says

Both attributes have "yes (non-additive)" under "Animatable". SVG Animations says what this means: "Some properties are defined as being animatable but only for non-additive animations". SMIL Animation 3.3.6 then lets `additive` and `accumulate` be ignored.

So with `orient="10"`, an animation with `by="90" dur="4s"` shows 22.5 after a second.

## What browsers do

All three add: 32.5 after a second, with `by` and with `additive="sum"`. With `from="0" to="90" accumulate="sum"` the second iteration goes on behind the first, 135 in its middle. `rotate="15"` with `by="45"` shows 26.25 (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/attributes.js`, asked on Jan 1 2027). Web-platform-tests has no test for it.

## What we do

The same as browsers: numbers and angles are added, whatever attribute they are of. Patterns of dashes, of which SVG 2 says the same in 13.5.6, aren't added here; browsers differ there ([disagreements](../disagreements.md)).

## What we suggest

Leave "(non-additive)" out at both attributes.
