# `getCharNumAtPosition` never ends

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §11.13.1 Interface SVGTextContentElement, `getCharNumAtPosition(point)`, step 5.

**What the text says.** _last_ is “the highest index assigned to a character”, _charnum_ is 0, and then:

> While _charnum_ < _last_:

The only step under it compares the character at _charnum_ with _point_ and sets _result_.

**The problem.** Nothing changes _charnum_, so the loop goes on for ever in a text with two characters or more. With a step that adds one, the last character would still not be looked at, because _last_ is its index and not the number of characters.

**A program.** On a page with `<svg width=400 height=40><text x=10 y=30 font-size=20>abcdef</text></svg>`:

```js
const text = document.querySelector("text"), point = document.querySelector("svg").createSVGPoint();
const found = [];
for (let i = 0; i < 6; i++) {
  const { x, y, width, height } = text.getExtentOfChar(i);
  Object.assign(point, { x: x + width / 2, y: y + height / 2 });
  found.push(text.getCharNumAtPosition(point));
}
point.x = 390;
console.log(...found, text.getCharNumAtPosition(point));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `0 1 2 3 4 5 -1`. They were run on Dec 30 2026. Where glyphs overlap they differ: with `x="10 10 10"` on the text, Chromium says 0 and Firefox 2 for a point in the middle of all three. The text means the last one, for the loop goes on when it has found a character.

**And step 1 counts other characters than the methods beside it.** It gives an index to “each character in the DOM within this element”, and `getNumberOfChars` and `getExtentOfChar` count the addressable ones alone (§11.1.1). So in `<text>   abc</text>` the first letter would have the index 3, of a text with 3 characters. For points in the middle of each letter all three log `0,1,2` there, and `0,1,2,3,4` for `a   b c`, which are the indices of the addressable characters (Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 in Ahem, asked on Jan 1 2027). Behind a part with `display: none` Firefox counts what is hidden: `0,3,4` for `a<tspan display="none">bc</tspan>de`, where the other two say `0,1,2`.

**What the transcription does.** The generated loop goes on up to _last_ and adds one to _charnum_ each time, and step 1 counts the addressable characters (`spec-data/svg2/20261006/corrections.txt`, `svg-get-char-num-at-position`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Reported and open: [w3c/svgwg#1255](https://github.com/w3c/svgwg/issues/1255) of Nov 17 2026. The newest draft has the same steps (read on Dec 30 2026).
