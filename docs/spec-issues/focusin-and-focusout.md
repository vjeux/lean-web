# Who fires `focusin` and `focusout`

**Section**: HTML (Review Draft of July 2026) §6.6.4, the focus update steps, steps 2.4 and 4.4; UI Events (Feb 21 2026) §3.3.4.3 and §3.3.4.4.

**What the texts say.** HTML fires `blur` and `focus`, and no other event. UI Events says of `focusin` that a user agent “MUST dispatch this event when an event target receives focus”, and that “the `focus` event MUST fire before the dispatch of this event type”; of `focusout` it says the same for the focus that is lost.

**The problem.** No list of steps fires the two, and HTML's steps, which say exactly what happens, leave them out.

**A program.**

```js
document.body.innerHTML = "<p><input id=a><input id=b></p>";
const [p] = document.body.children, [a, b] = p.children;
for (const type of ["focusin", "focus", "focusout", "blur"]) p.addEventListener(type, (e) => console.log(e.type, e.target.id, e.relatedTarget && e.relatedTarget.id));
for (const type of ["focus", "blur"]) a[`on${type}`] = (e) => console.log(e.type);
a.focus();
b.focus();
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `focus`, `focusin a null`, `blur`, `focusout a b` and `focusin b a`, run on Jan 1 2027. By HTML's steps alone it is `focus` and `blur`. At a window they fire neither.

**What the transcription does.** Behind `blur` at an element it fires `focusout`, and behind `focus` it fires `focusin`, with the same related target, unless a listener of `focus` has taken the focus away. The correction is in `spec-data/html/2026-07/corrections.txt`, `focusin-and-focusout`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
