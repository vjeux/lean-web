# A handler does not run where scripting is disabled, though a listener does

**Section**: HTML (Review Draft of July 2026) §8.1.8.1, the event handler processing algorithm, step 1, and getting the current value of the event handler, step 3.2.

**What the text says.** “If scripting is disabled for _eventTarget_, then return.” Scripting is disabled for a node whose document has no browsing context, such as one of `createHTMLDocument()` or `DOMParser`. So no handler runs there, also none that a program has set to a function. When only the value of a handler is asked for, its text is compiled unless the document is sandboxed.

**The problem.** A listener that `addEventListener()` adds runs at the same element: DOM's inner invoke asks nothing about scripting. Such a document has no scripts of its own, and it is the program around it that sets the handler. And the text of `onclick` in a document without a browsing context becomes a function when somebody asks for it.

**A program.**

```js
const other = document.implementation.createHTMLDocument("");
other.body.innerHTML = '<div onclick="1"></div>';
console.log(other.body.firstChild.onclick);
const element = other.createElement("div");
element.onclick = () => console.log("handler");
element.addEventListener("click", () => console.log("listener"));
element.click();
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `null`, `handler` and `listener`, run on Jan 1 2027. By the text it is a function and `listener`. web-platform-tests assert what the browsers do, for such documents and for sandboxed ones: `html/webappapis/scripting/events/event-handler-no-browsing-context.html` and `event-listener-sandboxed-scripts.html`, whose 16 tests all three pass.

**What the transcription does.** The first step is left out, and the text of a handler is *null* wherever scripting is disabled for the document. The corrections are in `spec-data/html/2026-07/corrections.txt`, `handlers-in-a-document-without-scripting`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** The tests name [whatwg/dom#1084](https://github.com/whatwg/dom/issues/1084).
