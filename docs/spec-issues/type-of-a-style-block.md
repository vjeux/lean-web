# Another `type` for a `style` element

**Section**: HTML (Review Draft of July 2026) §4.2.6, “The user agent must run the update a `style` block algorithm whenever any of the following conditions occur”.

**What the text says.** A block is updated when its element is popped off the parser's stack, becomes connected or disconnected, or gets other children. Step 4 of the algorithm asks for the element's `type`: with any but `text/css` there is no style sheet.

**The problem.** An attribute that changes is none of the three. So a block that gets `type="text/less"` keeps its rules, and one that gets `type="text/css"` has none until something else happens to it.

**A program.**

```js
const has = () => log(s.sheet !== null);   // s is <style id=s>a { }</style>
has(); s.type = "text/less"; has(); s.type = "text/css"; has(); s.removeAttribute("type"); has();
```

Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true`, `false`, `true` and `true`, and `load` comes again for each new style sheet. Run on Jan 2 2027.

**What the transcription does.** As the browsers: `WhenTheTypeOfAStyleElementIsSet` in `spec-data/html/2026-07/hooks.notation` updates the block when `type` is set or removed.

**Known elsewhere.** Not looked for yet.
