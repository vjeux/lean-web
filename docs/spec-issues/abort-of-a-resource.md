# `abort` when the load of a resource is given up

**Section**: UI Events (Working Draft of February 21 2026) §3.2.3.3, `abort`, with HTML (Review Draft of July 2026) §4.8.11.5, §4.8.4.3, §7.5.11.

**What the text says.** “A user agent MUST dispatch this event when the loading of a resource has been aborted, such as by a user canceling the load while it is still in progress.” Its targets are a `Window` and elements.

**The problem.** HTML, which has the steps of loading, fires `abort` at a media element alone, when its load is given up by another one. Where an image, a script, a style sheet, a frame or the document itself is given up, its steps fire `error` or nothing (§7.5.11, abort a document). So two standards say something else of the same moment, and one of them has steps.

**A program.** `/slow.png` is an address that doesn't answer for a long time.

```js
const frame = document.body.appendChild(document.createElement("iframe")), d = frame.contentDocument, log = [];
const image = d.body.appendChild(d.createElement("img"));
for (const type of ["abort", "error", "load"]) image.addEventListener(type, () => log.push(type));
image.src = "/slow.png";
setTimeout(() => { frame.contentWindow.stop(); setTimeout(() => console.log(log.join() || "nothing"), 500); }, 100);
```

**What browsers do.** Chromium 159.0.8154.112 logs `error`, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `nothing`, run on Jan 2 2027. No `abort` came in any of them for an image, a style sheet or a frame that was given up by `window.stop()`, for an image that got another address or whose document was opened again; nor in Chromium and Firefox for a script, an `object` or the document. A media element whose load begins again gets one, and so does an `XMLHttpRequest`, by its own standard.

**What the transcription does.** HTML's steps are the ones that run, so `abort` is fired where they fire it. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
