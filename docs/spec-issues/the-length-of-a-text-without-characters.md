# SVG 2: `getComputedTextLength()` of a text without characters

**In:** [SVG 2, 11.13.1](https://svgwg.org/svg2-draft/text.html#InterfaceSVGTextContentElement), `getComputedTextLength()` and `getSubStringLength(charnum, nchars)`.

## What the text says

The length is what `getSubStringLength(0, count)` would return, and _count_ is the number of characters. `getSubStringLength` throws an IndexSizeError when _charnum_ is "greater than the highest index assigned to a character". A text without characters has no such index, and 0 is above whatever stands for it. So `getComputedTextLength()` throws.

## What browsers do

It is 0 in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2, for `<text/>` and for one with `display="none"` (`tests/operations/svgtext.js`, asked on Jan 1 2027). Web-platform-tests asserts the same for both (`svg/text/scripted/getcomputedtextlength.html`).

`getSubStringLength(0, 1)` of `<text/>` throws in all three. Of a text with `display="none"` it throws in Chromium and WebKit, and is 0 in Firefox.

## What we do

`getComputedTextLength()` is 0 when there is no character. `getSubStringLength` throws, as the text says.

## Known elsewhere

Not reported, as far as we found. [w3c/svgwg#1257](https://github.com/w3c/svgwg/issues/1257), of Nov 2026, is about _nchars_ in the same steps. [The working group's page for it](https://w3c.github.io/svg-playground/svgwg/1257/) says that an empty text has no "highest index" (read on Jan 1 2027).
