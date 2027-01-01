# `selectSubString` can not select the last character

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §11.13.1 Interface SVGTextContentElement, `selectSubString(charnum, nchars)`, step 4.

**What the text says.**

> If _charnum_ ≥ _count_ or _end_ ≥ _count_, then throw an IndexSizeError.

_count_ is the number of characters and _end_ is _charnum_ + _nchars_.

**The problem.** _end_ is where the selection stops, so it is _count_ when the last character is selected. Read as written, no selection can have that character, and all of a text can not be selected.

**The selection itself.** The last step adds a range “whose start is the boundary point tuple (_node_, _charnum_)”, and _node_ is the element. An offset in an element counts its children, and not its characters. So `selectSubString(1, 1)` of `<text>Hello <tspan>world</tspan></text>` selects the `tspan`. All three browsers put the ends into the text nodes and select `e`, and so do we.

**A program.** On a page with `<svg><text>abcdef</text></svg>`:

```js
const text = document.querySelector("text");
for (const [charnum, nchars] of [[0, 6], [0, 5], [5, 1], [0, 10], [6, 1]]) {
  try {
    text.selectSubString(charnum, nchars);
    console.log(getSelection().toString());
  } catch (error) {
    console.log(error.name);
  }
}
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `abcdef`, `abcde`, `f`, `abcdef` and `IndexSizeError`: only _charnum_ has to be a character, and what goes on behind the last one stops there. They were run on Dec 29 2026.

**What the transcription does.** The step throws only for _charnum_, and an _end_ beyond _count_ becomes _count_ (`spec-data/svg2/20261006/corrections.txt`, `svg-select-sub-string`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. `getSubStringLength`, the method before it, has no such rule in the text either.

**Known elsewhere.** The newest draft has the same step (read on Dec 29 2026). [w3c/svgwg#1254](https://github.com/w3c/svgwg/issues/1254), of Nov 2026, is about it, and about the selection that step 6 makes. [The working group's page for it](https://w3c.github.io/svg-playground/svgwg/1254/) has the same answers of Chrome 160, Firefox 162 and Safari 27.0 (read on Jan 1 2027).
