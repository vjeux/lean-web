# The line around a text that is made less wide is made less wide, too

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.5 Text styles, the text preparation algorithm, step 9, and §4.12.5.1.12 Drawing text to the bitmap, `strokeText()`.

**What the text says.** Where a text is wider than _maxWidth_, “change _font_ to have a more condensed font (if one is available or if a reasonably readable one can be synthesized by applying a horizontal scale factor to the font) or a smaller font”. The result of the algorithm is an array of glyph shapes, and for `strokeText` “this's stroke style must be applied to the result of tracing the shapes using the object implementing the `CanvasText` interface for the line styles”.

**The problem.** The factor is one of the font, so the shapes are less wide, and their lines are as wide as `lineWidth` says on all sides. Browsers trace the shapes first and make what comes of it less wide: a line of 4 pixels around a glyph that is made half as wide is 2 pixels wide at its sides and 4 above and below. Dashes are shorter along the upper and the lower edge in the same way.

**A program.** On a page with `<canvas width=14 height=14></canvas>`, and the font [Ahem](https://www.w3.org/Style/CSS/Test/Fonts/Ahem/), whose `X` is a square:

```js
const context = document.querySelector("canvas").getContext("2d");
context.font = "10px Ahem"; context.lineWidth = 4;
context.strokeText("X", 3, 10, 5);
console.log([0, 1, 2, 3, 4, 5].map((x) => context.getImageData(x, 6, 1, 1).data[3]).join(" "));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit (Playwright's build 2413) log `0 0 255 255 0 0`: the line is 2 pixels wide, from 2 to 4. By the text it is 4 pixels wide, from 1 to 5: `0 255 255 255 255 0`. They were run on Jan 1 2027 (`strokeText that is made half as wide` of `tests/operations/text.js`).

**What the transcription does.** `TracedShapes` traces a glyph as wide as it was, and makes the result less wide (`spec-data/html/2026-07/canvas-state.notation`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The Web Platform Tests of Dec 28 2026 have no stroke with a width: of their files for `maxWidth` all fill. The issues of whatwg/html were not searched.
