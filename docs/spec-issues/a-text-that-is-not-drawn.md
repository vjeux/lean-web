# SVG 2: the characters of a text in `defs`

**In:** [SVG 2, 11.13.1](https://svgwg.org/svg2-draft/text.html#InterfaceSVGTextContentElement), `getNumberOfChars()`; [11.1.1](https://svgwg.org/svg2-draft/text.html#Definitions), "addressable character"; [6.8](https://svgwg.org/svg2-draft/styling.html#UAStyleSheet), the user agent style sheet.

## What the text says

`getNumberOfChars()` of an element that isn't rendered is 0, and characters "within an element with a value of none for the 'display' property" are not addressable. The user agent style sheet gives `display: none` to `defs`, `clipPath`, `mask`, `marker`, `pattern` and `symbol`. So a text in one of them has no characters, and no place for any.

Read like that, a text in a `clipPath` could clip nothing, and a text in a `pattern` could not be drawn.

## What browsers do

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 lay out a text in each of the six. All three say that `<defs><text x="10" y="20">ab</text></defs>` has 2 characters, the first at 10, 20 (`tests/operations/svgtext.js`, asked on Jan 1 2027). A text in `title` has none in all three. They differ for `linearGradient`, where WebKit counts 2, and below `<g display="none">`, where Chromium and WebKit do.

## What we do

A text in these six elements is laid out as anywhere else. All other elements without a display leave out what is in them, as the text says.

## Known elsewhere

[w3c/svgwg#1260](https://github.com/w3c/svgwg/issues/1260), of Nov 2026, asks the same. [The working group's page for it](https://w3c.github.io/svg-playground/svgwg/1260/) has the same answers of Chrome 160, Firefox 162 and Safari 27.0 (read on Jan 1 2027).
