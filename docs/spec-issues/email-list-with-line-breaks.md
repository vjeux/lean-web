# Line breaks in a list of email addresses

**Section**: HTML (Review Draft of July 2026) §4.10.5.1.5 Email state, “When the `multiple` attribute is specified on the element”, the value sanitization algorithm.

**What the text says.** The value is split on commas, each part loses the whitespace around it, and the parts come together again with commas in between. Of line breaks it says nothing.

**The problem.** A line break inside of a part stays in the value. Every other state with a text begins with “strip newlines from the value”, also this one without `multiple`, and the same section doesn't allow a user to give an address one.

**A program.**

```js
const input = document.createElement("input");
input.type = "email";
input.multiple = true;
input.value = "a\nb, c";
console.log(JSON.stringify(input.value));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `"ab,c"`; by the text it is `"a\nb,c"`. They were run on Jan 2 2027.

**What the transcription does.** The newlines go first (`SanitizeAListOfAddresses` in `spec-data/html/2026-07/values.notation`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.
