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

**The same for what is wrong in a source text.** “Let _result_ be ParseScript(_source_, _settings_'s realm, _script_)” (§8.1.4.3, creating a classic script, step 10) gives a *SyntaxError* that ECMA-262 makes in the current realm, while the parser of a page or a fetch creates the script and no context is there. So do the steps for a JavaScript module, a WebAssembly module and a JSON module, and those for an import map (§4.12.1.1, prepare the `script` element). In Chromium and Firefox the error that `onerror` gets is of the script's own realm, also when a script of another realm has inserted the element; WebKit's build gives *null* and “Script error.” for a classic script then, and for a JSON module the script's own realm, too (Jan 1 2027).

**The same for steps in parallel.** “To run steps in parallel means those steps are to be run, one after another, at the same time as other logic in the standard” (§2.1.1), and some of them make objects as well: `WebAssembly.compile()` compiles in parallel, and the *CompileError* and the `Module` that it makes have no realm by the steps. In Chromium 159.0.8154.112 and in the shells of SpiderMonkey 162.0.2 and JavaScriptCore 331672 both are of the realm of the function that was called, and so is the instance of `instantiate()`. Run on Jan 1 2027.

**What the transcription does.** The steps of a global task run in the realm of its global object, and those of a microtask and those in parallel in the realm that was the current one when they were begun: an execution context with that realm and no script is on the stack for them. “If the JavaScript execution context stack is now empty, perform a microtask checkpoint” does not count that context, so that a checkpoint comes where it came before. A script's source text, and that of an import map, is read in such a context with the realm of its settings object. The corrections are in `spec-data/html/2026-07/corrections.txt`, `steps-without-a-realm`, and for steps in parallel it is the operation that begins them (`InParallel` of `job-hooks.notation`). And [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** Not looked for yet.
