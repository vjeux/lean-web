# The title of an SVG document that has none

**Section**: HTML (Review Draft of July 2026) §3.1.7 DOM tree accessors, the getter of `document.title`, step 1.

**What the text says.** If the document element is an SVG `svg` element, _value_ is the child text content of the first SVG `title` element that is a child of the document element.

**The problem.** Nothing says what it is when there is no such element. Step 2 says it for the `title` element of HTML: the empty string.

**A program.**

```js
const drawing = document.implementation.createDocument("http://www.w3.org/2000/svg", "svg");
console.log(JSON.stringify(drawing.title));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `""`, run on Jan 1 2027.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `title-of-a-drawing-that-has-none`). Step 1 gives the empty string then, as step 2 does. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported. The living standard has the same words on Jan 1 2027.
