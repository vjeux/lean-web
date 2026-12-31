# The end of an HTTP quoted string is one code point too far

**Section**: Fetch (Review Draft of December 2026) §2.2 HTTP, “collect an HTTP quoted string”, step 7.

**What the text says.** The loop ends at the quotation mark: “Let _quoteOrBackslash_ be the code point at _position_ within _input_. Advance _position_ by 1. … Otherwise: Assert: _quoteOrBackslash_ is U+0022 ("). Break.” Behind it: “If _extractValue_ is true, then return _value_. Return the code points from _positionStart_ to _position_, inclusive, within _input_.”

**The problem.** The position is behind the quotation mark already, so “inclusive” takes one code point more, and at the end of the input there is none. The table of examples that the text has under this algorithm says otherwise: for the input `"Hello" World` it has the output `"Hello"` and the final position 7, where this step gives `"Hello" ` with a space at its end; for `"Hello \\ World\""` it has the whole input, where the step asks for a code point behind its end.

**A program.** “Get, decode, and split” takes the string as it is, and a list with a quoted string in it is split there:

```js
const headers = new Headers({ "content-type": "text/plain;x=\"a,b\", text/html" });
console.log((await new Response("", { headers }).blob()).type);
```

**What browsers do.** Not a way to see the step by itself: a page gets no such string. For a response with the header ``` `Content-Type: text/html;charset="a,b"` ```, whose value ends with the quotation mark, `response.blob()` has the type `text/html;charset="a,b"` in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit (run on Dec 31 2026). As the step is written, the run would stop there.

**What the transcription does.** The code points up to _position_, without the one at it (`spec-data/fetch/2026-12/corrections.txt`, `end-of-a-quoted-string`): with that all three rows of the table hold. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
