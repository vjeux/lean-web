# A window has no property for the `id` of an element that is not HTML's

**Section**: HTML (Review Draft of July 2026) §7.2.2.3 Named access on the `Window` object: the supported property names of a `Window` object, and its named objects.

**What the text says.** A window supports “the value of the `id` content attribute for all HTML elements that have a non-empty `id` content attribute and are in a document tree with _window_'s associated `Document` as their root”, and the named objects with a name are “HTML elements that have an `id` content attribute whose value is _name_”. An HTML element is one in HTML's namespace (§2.1.3).

**The problem.** All three browsers take an element of any namespace, and pages with SVG in them use that.

**A program.**

```js
document.body.innerHTML = '<svg id="s"></svg>';
console.log(typeof window.s, "s" in window);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `object true`, run on Jan 1 2027. By the text it is `undefined false`.

**What the transcription does.** An element of any namespace gives its `id` to the window. The `name` of an element stays as the text has it, for `embed`, `form`, `img` and `object` of HTML alone. The corrections are in `spec-data/html/2026-07/corrections.txt`, `names-of-elements-in-other-namespaces`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** Not looked for yet.
