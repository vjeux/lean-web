# Which object `new Option()` gives

**Section**: HTML (Review Draft of July 2026) §4.10.10 `Option()`, §4.8.4.1 `Image()` and §4.8.9 `Audio()`, step 2, and Web IDL (September 2026) §3.7.2, “create a legacy factory function”.

**What the texts say.** Web IDL makes an object of the interface for _NewTarget_, runs the steps of the function on it, and returns that object. HTML's steps make another one, “Let _option_ be the result of creating an element given _document_, *"option"*, and the HTML namespace”, and end with “Return _option_”.

**The problem.** What HTML's steps return goes nowhere, and the object that Web IDL returns has no node document, no local name and no attributes.

**A program.**

```js
class X extends Option {}
const x = new X("a");
log(x instanceof X, x.localName, x.text);
```

Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true option a`. Run on Jan 2 2027.

**What the transcription does.** The object of Web IDL becomes the element: `TheObjectAsAnElement` in `spec-data/html/2026-07/select.notation`, which the corrections `objects-of-factory-functions` put in the place of step 2.

**Known elsewhere.** Not looked for yet.
