# SVG 2: `getRotationOfChar()` of a letter that stands upright

**In:** [SVG 2, 11.13.1](https://svgwg.org/svg2-draft/text.html#InterfaceSVGTextContentElement), `getRotationOfChar(charnum)`.

## What the text says

The method returns "the angle in degrees that represents the direction of the cluster's advance". In a line that goes down, the advance goes down for each letter. So the angle is 90 degrees for a letter that lies on its side, and for one that stands upright.

## What browsers do

With `writing-mode: vertical-rl` and `text-orientation: upright` it is 0 in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, and 90 with `sideways` or `mixed` (`tests/operations/svgtext.js`, asked on Jan 1 2027). That is how the glyph is turned. Web-platform-tests asserts it, too (`svg/text/scripted/getrotationofchar.html`).

Letters that go from right to left have the angle 0 in all three, and not 180.

## What we do

The angle is that of the glyph: what its line, `rotate` and a path turn it by.

## Known elsewhere

[w3c/svgwg#1258](https://github.com/w3c/svgwg/issues/1258), of Nov 2026, says the same. [The working group's page for it](https://w3c.github.io/svg-playground/svgwg/1258/) has the same answers of Chrome 160, Firefox 162 and Safari 27.0 (read on Jan 1 2027).
