# The active element of a document without a body

**Section**: HTML (Review Draft of July 2026) §6.6.6, the `activeElement` getter steps, step 6.

**What the text says.** While nothing has the focus, the active element is the body element. Without one, “if _candidate_'s document element is non-null, then return that document element”.

**The problem.** In a document of HTML no browser does that: without a `body` or a `frameset` there is no active element.

**A program.**

```js
const other = document.implementation.createHTMLDocument("");
other.body.remove();
console.log(other.activeElement);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `null`, run on Jan 1 2027, and the same for a page of `application/xhtml+xml` whose `body` is gone. By the text it is the `html` element. For a document of other XML they differ: Firefox gives the root, as the text says, and the other two *null*.

**What the transcription does.** In a document of HTML, or of the type `application/xhtml+xml`, it is *null*. Firefox gives the root of such a document when a program has made it with `createDocument()`, where the other two give *null*. The correction is in `spec-data/html/2026-07/corrections.txt`, `active-element-without-a-body`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
