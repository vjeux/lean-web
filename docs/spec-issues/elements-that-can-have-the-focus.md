# Which elements can have the focus

**Section**: HTML (Review Draft of July 2026) §6.6.2, the table of focusable areas, its first row, with §6.6.3.

**What the text says.** An element can have the focus when it has a `tabindex` or the user agent determines it, isn't disabled or inert, and is “either being rendered, delegating its rendering to its children, or being used as relevant canvas fallback content”.

**The problem.** In two places all three browsers do otherwise.

1. An element with `display: contents` delegates its rendering to its children. By the text it can have the focus, and in no browser it can, also when it has a `tabindex`. In the fallback content of a `canvas` it can.
2. An element with `visibility: hidden` or `collapse` is being rendered, since it has a box. By the text it can have the focus, and in no browser it can.

**A program.**

```js
for (const style of ["", "display: contents", "visibility: hidden", "visibility: collapse", "opacity: 0"]) {
  const button = document.body.appendChild(document.createElement("button"));
  button.textContent = "x";
  button.setAttribute("style", style);
  button.focus();
  console.log(style, document.activeElement.localName);
  button.remove();
}
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `button` for no style and for `opacity: 0`, and `body` for the three others, run on Jan 1 2027. By the text it is `button` five times.

**What the transcription does.** The condition is an operation of ours, `IsShownForTheFocus` in `spec-data/html/2026-07/focus.notation`, since the text has it in a table: it asks for a box and for a visible one. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
