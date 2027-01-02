# A number that is too large

**Section**: HTML (Review Draft of July 2026) §2.3.4.3 and §4.10.5.1.12, “The value sanitization algorithm is as follows: If the value of the element is not a valid floating-point number, then set it to the empty string instead.”

**What the text says.** `1e400` is a valid floating-point number: one digit, an `e` and three digits. So an `input` of the type `number` keeps it.

**The problem.** The rules for parsing have no number for it: “Let _S_ be the set of finite IEEE 754 double-precision floating-point values except −0, but with two special values added: 2¹⁰²⁴ and −2¹⁰²⁴. … If _rounded-value_ is 2¹⁰²⁴ or −2¹⁰²⁴, return an error.” The element has a value, then, that is no number.

**What the transcription does.** The value becomes the empty string, as in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, run on Jan 2 2027: `IsAValidFloatingPointNumber` in `spec-data/html/2026-07/input-values.notation`.

**Known elsewhere.** Not looked for yet.
