# An inert element that is edited is still said to be editable

**Section**: HTML (Review Draft of July 2026) §6.3, inert subtrees, with §6.8.1, `isContentEditable`, and §4.16.3, `:read-write`.

**What the text says.** When a node is inert, “If it is editable, the node behaves as if it were non-editable.” `isContentEditable` returns “true if the element is either an editing host or editable, and false otherwise”.

**The problem.** It isn't said whether that is a way to behave, too: whether `isContentEditable` is *false* for an inert element, and whether `:read-write` matches it.

**A program.**

```js
document.body.innerHTML = "<div contenteditable inert><b>x</b></div>";
const b = document.querySelector("b");
console.log(b.isContentEditable, b.parentNode.isContentEditable, b.matches(":read-write"));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true true true`, run on Jan 2 2027.

**What the transcription does.** The sentence is about what a user can do with the node. What a program asks for, and the pseudo-class, are as if it weren't inert.

**Known elsewhere.** Not looked for yet.
