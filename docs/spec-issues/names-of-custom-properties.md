# The name of a custom property is written as an identifier

**Section**: CSSOM 1 §6.6 CSS Declaration Blocks, “serialize a CSS declaration”, step 2, beside CSS Variables 1 §4.1.

**What the text says.** “Append _property_ to _s_.”

**The problem.** The name of a custom property can have any character. `--a;b` is one, written `--a\;b`, and what the step writes, `--a;b: x;`, is another declaration when it is read again: none, and the rest of a rule. CSS Variables says that the names “must be serialized as the exact code point sequence provided by the author”, which is about their case.

**A program.**

```js
const { style } = document.createElement("div");
style.cssText = "--a\\;b: x";
console.log(style.cssText);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027, log `--a\;b: x;`, and the same for eleven other names: each is written as “serialize an identifier” (CSSOM 1 §2.1) has it. So `--\61 b` comes out as `--ab`, and `--\\` and `--a\:b` keep their escapes.

**What web-platform-tests asserts.** `css/cssom/variable-names.html` sets `cssText` to what it gives, for six names, and expects the same declaration.

**What the transcription does.** As the browsers: the correction is in `spec-data/cssom-1/20210826/corrections.txt`. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
