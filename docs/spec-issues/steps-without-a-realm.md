# The steps of a task and of a microtask make objects in no realm

**Section**: HTML (Review Draft of July 2026) §8.1.7.2 Queuing tasks, “queue a global task” and “queue a microtask”, with §8.1.4.4 Calling scripts, “clean up after running script”, step 3.

**What the text says.** A task has “a series of steps specifying the work to be done by the task” (§8.1.7.1), and the event loop performs them (§8.1.7.3, step 2.6). Many of them make an object: “signal abort given _signal_ and a new *"TimeoutError"* `DOMException`” (DOM §3.2, the static `timeout()` method), “reject _p_ with a `TypeError`” (Fetch §5.6). An exception is “created in the current realm” (Web IDL §3.14.3), and the current realm is that of the running execution context (ECMA-262 §9.4).

**The problem.** No execution context is on the stack while the event loop performs such steps. So there is no current realm, and nothing says in which realm the exception is made.

**A program.** In a page with a frame of the same origin:

```js
const other = document.querySelector("iframe").contentWindow;
const signal = other.AbortSignal.timeout(1);
setTimeout(() => console.log(signal.reason instanceof other.DOMException), 50);
other.fetch("http://localhost:1/").catch((error) => console.log(error instanceof other.TypeError));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `true` twice: the exceptions are of the realm of the global object that the task was queued for. Run on Jan 1 2027. In all three, the chunks of a byte stream of the frame that `tee()` copies in a microtask are of the frame's realm, too.

**What the transcription does.** The steps of a global task run in the realm of its global object, and those of a microtask in the realm that was the current one when it was queued: an execution context with that realm and no script is on the stack for them. “If the JavaScript execution context stack is now empty, perform a microtask checkpoint” does not count that context, so that a checkpoint comes where it came before. The corrections are in `spec-data/html/2026-07/corrections.txt`, `steps-without-a-realm`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** Not looked for yet.
