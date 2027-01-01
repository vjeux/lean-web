# SVG 2: a chunk of a text "as if it were a single path"

**In:** [SVG 2, 11.9](https://svgwg.org/svg2-draft/text.html#TextRenderingOrder), "Text rendering order".

## What the text says

Each chunk of a text "is filled and stroked as if it were a single path": all glyphs in the chunk are filled, and then all glyphs are stroked at once. A new chunk begins with an `x` or `y`, and not with a `tspan`, a `dx`, a `dy` or a `rotate`.

It says nothing of a chunk whose parts have different paints.

## What browsers do

In Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 each element's own letters are filled and stroked before what comes behind them (`tests/operations/textpictures.js`, asked on Jan 1 2027):

- `a<tspan stroke="none" fill="lime">a</tspan>` with a blue stroke: the second letter covers half of the first one's stroke.
- `<text dx="0 -1" fill-opacity=".6">aa</text>`: where the two letters overlap, the color is there twice. So a letter that `dx` moves is painted by itself, also within one element.
- `<text dx="0 -1" fill="red" stroke="blue">aa</text>`: the second letter's fill covers the first one's stroke.

They differ for letters that nothing moves. Where two strokes touch, Firefox paints once, as the text says, and the other two twice.

## What we do

A text is painted in the order of its text nodes. Within one, the letters of a chunk are one path, up to a letter that `dx`, `dy` or `rotate` moves or turns.

## Known elsewhere

[w3c/svgwg#1279](https://github.com/w3c/svgwg/issues/1279) asks the same. [The working group's page for it](https://w3c.github.io/svg-playground/svgwg/1279/) says that no browser follows the sentence across a `tspan`, and that Chrome 160 and Safari paint letters within one element one by one (read on Jan 1 2027).
