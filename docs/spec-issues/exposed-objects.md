# Every `object` and `embed` gives its name to the document

**Section**: HTML (Review Draft of July 2026) §3.1.7 DOM tree accessors, _exposed_, with the supported property names of a `Document` and its named elements.

**What the text says.** An `embed` or an `object` only counts when it is exposed: no `object` around it is exposed, and an `object` that shows its fallback content has no `object` and no `embed` in it.

**The problem.** In no browser does a name come or go by this. An `object` with an `embed` in it gives its name whether it shows its fallback content or not, and so does the `embed`.

**A program.**

```js
document.body.innerHTML = "<object id=a><embed name=b></object>";
console.log(document.a.localName, document.b.localName);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `object embed`, and so they do when the `object` loads a page. They were run on Jan 1 2027 with 17 pages, and WPT asserts it (`html/dom/documents/dom-tree-accessors/nameditem-names.html`, `nameditem-07.html`). Read as written, `document.a` is *undefined* as long as the `object` shows its fallback content, and `document.b` from then on that it doesn't.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `exposed-objects`). Every `object` and `embed` is exposed. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Repaired upstream since the review draft: whatwg/html#12823 of Aug 24 2026 takes the word out, and a name counts for every `object` and `embed`.
