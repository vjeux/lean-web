# What a script has parsed waits for tasks that a script can't wait for

**Section**: HTML (Review Draft of July 2026) §13.2.7 The end, “once the user agent stops parsing the document”, steps 5 to 9, with §8.1.7.3 “spin the event loop”.

**What the text says.** When a parser has come to the end of its input, its document fires `DOMContentLoaded` in a task that is queued on the DOM manipulation task source (step 6), the parser spins the event loop until no script is left and nothing delays the load event (steps 7 and 8), and another task makes the document complete and fires `load` (step 9). “Spin the event loop until” stops the task that runs, and goes on in another one.

**The problem.** A script can be the one that lets a parser run to its end: by `document.close()`, by `new DOMParser().parseFromString(…)`, or by `innerHTML`, whose algorithms expect the finished document when the parser returns. Read as written, they get a parser whose end is still to come, and steps 7 and 8 stop the task in which the script runs, in the middle of the script.

**A program.**

```js
const log = [];
const own = document.implementation.createHTMLDocument("");
own.open();
own.addEventListener("DOMContentLoaded", () => log.push("DOMContentLoaded"));
own.write("<p>");
own.close();
console.log(log.join(), own.readyState);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 print `DOMContentLoaded complete`: both tasks' steps have run when `close()` returns. In a document that a window has, all three fire `DOMContentLoaded` before `close()` returns. Chromium and WebKit fire `load` there, too, and Firefox does so in a later task, as the text says. They were run on Jan 1 2027. (A document of `DOMParser` is complete in Chromium and WebKit when a program gets it, and stays `uninitialized` in Firefox.)

**What the transcription does** (`spec-data/html/2026-07/corrections.txt`, `end-of-parsing-in-a-script`). To spin the event loop until something that already holds is to go on. The steps of `DOMContentLoaded` run in the task that parses. Those that make the document complete do so as well when no window has the document, and otherwise in a task of their own, as the text says. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** whatwg/html#13361, which is open, takes the spinning out of these steps.
