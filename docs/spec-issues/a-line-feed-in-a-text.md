# SVG 2: two rules for a line feed in a text

**In:** [SVG 2, 11.10.3.2](https://svgwg.org/svg2-draft/text.html#LegacyXMLSpace), "Legacy white-space handling, the 'xml:space' property"; [6.8](https://svgwg.org/svg2-draft/styling.html#UAStyleSheet), the user agent style sheet.

## What the text says

With `xml:space="default"`, which is also the initial value, a viewer first "will remove all newline characters". So `ab`, a line feed and `cd` are shown as `abcd`.

The user agent style sheet of the same text has one rule for `xml:space`, and it is for `preserve`. Any other text has `white-space-collapse: collapse`, and CSS turns a line feed between two letters into a space.

## What browsers do

Chromium 159.0.8154.112 and Firefox 162.0.2 show a space, with and without `xml:space="default"`. WebKit 27.2 removes the line feed (`tests/operations/svgtext.js`, asked on Jan 1 2027; [its bug 278524](https://bugs.webkit.org/show_bug.cgi?id=278524)). Web-platform-tests asserts the space (`svg/text/scripted/xml-space-dynamic-text-change.html`).

## What we do

`xml:space` says which `white-space-collapse` an element has, `preserve-spaces` or `collapse`, and CSS does the rest. So a line feed becomes a space.

## Known elsewhere

[w3c/svgwg#1261](https://github.com/w3c/svgwg/issues/1261), of Nov 2026, says that "normalizing whitespace" isn't defined for `getNumberOfChars()`; [the working group's page for it](https://w3c.github.io/svg-playground/svgwg/1261/) names WebKit's bug (read on Jan 1 2027). SVG 2 itself says that its section "should be simplified", by way of the style sheet.
