# A listener of `blur` that moves the focus

**Section**: HTML (Review Draft of July 2026) §6.6.4, the focus update steps.

**What the text says.** Step 2 fires `blur` at each entry of the old chain, and step 4 goes through the new chain: it designates each focusable area as the focused one of its document and fires `focus` there. Nothing asks whether a listener has done something meanwhile.

**The problem.** By the text the focus goes where it was asked for, whatever a listener of `blur` did. When the listener gave it to another element, that one loses it again without a `blur`. And while `blur` is fired, the old element still has the focus. In the browsers it has lost it by then, what a listener did counts, and an element that can't have the focus any more doesn't get it.

**A program.**

```js
document.body.innerHTML = "<input id=a><input id=b><input id=c>";
const [a, b, c] = document.body.children, log = (e) => console.log(e.type, e.target.id, document.activeElement.id || "body");
for (const e of [a, b, c]) e.onblur = e.onfocus = log;
a.focus();
a.addEventListener("blur", () => c.focus(), { once: true });
b.focus();
console.log(document.activeElement.id);
c.addEventListener("blur", () => b.remove(), { once: true });
b.focus();
console.log(document.activeElement.id || "body");
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `focus a a`, `blur a body`, `focus c c`, `c`, `blur c body` and `body`, run on Jan 1 2027. By the text it is `blur a a`, and `b` has the focus both times.

**What the transcription does.** Behind step 2 the steps end when an element has the focus already, or when the one that was asked for can't have it any more. Firefox still gives it to one that a listener has disabled or hidden, and `docs/disagreements.md` has the row. The correction is in `spec-data/html/2026-07/corrections.txt`, `listeners-that-move-the-focus`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
