# SVG 2: words in attributes that are no presentation attributes, in capitals or with white space

**In:** [SVG 2, 4.2](https://svgwg.org/svg2-draft/types.html#syntax), for SVG 2, Filter Effects 1, CSS Masking 1 and SVG Animations 2.

## What the text says

Of an attribute that is no presentation attribute and has its values in the CSS Value Definition Syntax: "this is done by parsing the attribute's value according to the grammar given in attribute definition table. Note that this allows CSS comments and escapes to be used in such attributes."

In that syntax a keyword can be written in capitals, and white space around it is nothing. So `gradientUnits="USERSPACEONUSE"`, `spreadMethod=" repeat"` and `mode="screen/**/"` have the same values as without these.

## What browsers do

All three take none of them, and the attribute has its initial value: `gradientUnits`, `spreadMethod`, `patternUnits`, `patternContentUnits`, `clipPathUnits`, `maskUnits`, `filterUnits`, `markerUnits`, `orient`, `lengthAdjust`, `method`, `mode`, `type`, `operator`, `edgeMode`, `stitchTiles`, `xChannelSelector` and `preserveAlpha`, each asked with capitals, with a space in front and with a comment behind (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/reflecting.js`, asked on Jan 1 2027). `additive`, `accumulate` and `calcMode` of an animation are the same in Chromium and WebKit, and Firefox lets such an animation have no effect.

Numbers and lengths can have white space around them in all three, and presentation attributes capitals: `fill="RED"`, `text-anchor="END"`.

## What we do

The same as browsers: an attribute whose value is a word has it only as it stands.

## What we suggest

Say that such an attribute is compared with its keywords, as HTML does for enumerated attributes, or that they are case-sensitive.
