# Where a line ends by CSS Text, and in no browser

**Clause**: CSS Text 4 §6.2, `line-break`, and §5.1, line breaking details.

**What the text says.**

- “The following breaks are forbidden for `normal` and `strict` line breaking and allowed in `loose`: breaks before Japanese small kana or the Katakana-Hiragana prolonged sound mark, i.e. characters from the Unicode line breaking class `CJ`.”
- “Any Unicode character with the `BK` and `NL` line breaking class, must be treated as forced line breaks”, regardless of `white-space`.

**The problem.** All three browsers allow the first ones with `normal`, and keep them for `strict` alone. And none ends a line with room left behind U+000B, U+000C (BK) or U+0085 (NL).

**A program.**

```js
const of = (style, text) => {
  document.body.innerHTML = `<p lang=ja style="font:20px monospace;${style}">${text}`;
  return Math.round(document.querySelector("p").getBoundingClientRect().height / 20) > 1;
};
console.log(of("width:0;line-break:normal", "一ァ"), of("width:0;line-break:strict", "一ァ"), of("width:900px", "a\u0085b"));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true false false`, run on Jan 2 2027. By the text it is `false false true`. Behind U+2028 and U+2029, which have BK too, WebKit ends a line with room, as the text says, and the other two don't.

**What the Lean does.** `Unicode.Segmentation.cssLineBreaks` does as all browsers do in both: a small Kana begins a line with `normal`, and behind U+0085 a line can end and need not. U+000B and U+000C are like marks, as in Chromium and WebKit. U+2028 and U+2029 end a line, by the text and WebKit. Where the three differ, it is the text's. The set of rules for `auto`, `loose`, `normal` and `strict` is free but for what §6.2 asks, and it is UAX #14's with what all three browsers have otherwise: behind a space a line can end whatever follows, and in ASCII no line ends in `$(`, `)%` and `/1`.

**Known elsewhere.** Not searched yet.
