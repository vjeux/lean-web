# A handler cancels an event that can't be canceled

**Section**: HTML (Review Draft of July 2026) §8.1.8.1, the event handler processing algorithm, step 6, beside DOM §2.2.

**What the text says.** When a handler returns *false*, or *true* where it is that of `error` at a window, or anything but *null* for `beforeunload`: “set _event_'s canceled flag”.

**The problem.** DOM has an algorithm with the same name, “To set the canceled flag, given _event_ (an event), if _event_'s `cancelable` attribute value is true and _event_'s in passive listener flag is unset, then set _event_'s canceled flag, and do nothing otherwise”, and `preventDefault()` and `returnValue` use it. HTML sets the flag itself, so a handler can cancel what `preventDefault()` in the same handler can't.

**A program.**

```js
const element = document.createElement("div");
element.onclick = () => false;
const event = new Event("click");
console.log(element.dispatchEvent(event), event.defaultPrevented);
window.onerror = () => true;
console.log(window.dispatchEvent(new ErrorEvent("error", { message: "m" })));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true false` and `true`: the event isn't canceled. Run on Jan 1 2027.

**What the transcription does.** The three steps set the flag by DOM's algorithm (`spec-data/html/2026-07/corrections.txt`, `canceled-flag-by-a-handler`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
