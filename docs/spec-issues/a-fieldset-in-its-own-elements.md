# A `fieldset` in its own `elements`

**Section**: HTML (Review Draft of July 2026) §4.10.15, “The `elements` IDL attribute must return an `HTMLCollection` rooted at the `fieldset` element, whose filter matches listed elements”, and DOM (December 2026) §4.2.10, “The collection then represents a view of the subtree rooted at the collection's root, containing only nodes that match the given filter.”

**What the texts say.** A `fieldset` is a listed element, and the root of a subtree is in it. So the collection of a `fieldset` without any control has one element, the `fieldset`.

**The problem.** Nobody means that. The lists of DOM itself avoid it in their filters, “matches only descendant elements”, and `elements` of a `form` can't meet it, for a `form` is no listed element.

**A program.**

```js
const f = document.createElement("fieldset");
log(f.elements.length);
```

Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `0`. Run on Jan 2 2027.

**What the transcription does.** As the browsers: `TheElementsOfAFieldset` in `spec-data/html/2026-07/select.notation`.

**Known elsewhere.** Not looked for yet.
