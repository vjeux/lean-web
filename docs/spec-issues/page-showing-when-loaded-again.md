# A document that a script opens anew is loaded while its page shows already

**Section**: HTML (Review Draft of July 2026) §13.2.7 The end, “once the user agent stops parsing the document”, steps 9.5 to 9.11, with §8.4.1 Opening the input stream, the document open steps.

**What the text says.** When a parser comes to its end, a task fires `load` at the window. Then it says “Assert: `Document`'s page showing is false”, sets that to true, and fires `pageshow`. `document.open()` gives a document that was loaded before a new parser, which comes to its end in the same way.

**The problem.** Nothing sets “page showing” back to false for a document that stays where it is. So the assertion fails for every document that a script opens after it was loaded. And read without the assertion, a `load` listener that opens the document and adds itself again would be called again and again.

**A program.** In a page:

```js
addEventListener("load", () => {
  document.open();
  addEventListener("load", () => console.log("load"));
  addEventListener("pageshow", () => console.log("pageshow"));
  document.write("a");
  document.close();
}, { once: true });
```

**What browsers do**, run on Jan 1 2027 (Chromium 159.0.8154.112, Firefox 162.0.2, Playwright's build 2413 of WebKit):

| The document is opened | Chromium | Firefox | WebKit |
|---|---|---|---|
| in its `load` event, as above | `pageshow`, of the first loading | the same | the same |
| in a timer behind it | `load`, `pageshow` | `load` | `load` |
| in its `pageshow` event | neither | `load` | neither |
| in its `DOMContentLoaded` event | `load`, `pageshow` | `load` | `load`, `pageshow` |

So none of them fires a second `load` for what was opened in a `load` event, and two of three fire no second `pageshow`.

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `page-showing-when-loaded-again`). A parser that was made in the `load` event of its document fires none when it comes to its end. `pageshow` is fired when the page was not showing before. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
