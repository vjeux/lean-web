# A task is no running task any more once a microtask has run in it

**Section**: HTML (Review Draft of July 2026) §8.1.7.3 Processing model, “perform a microtask checkpoint”, step 3.4, with §8.1.4.4 Calling scripts, “prepare to run script”, step 2.

**What the text says.** The event loop sets its currently running task to the task that it has taken, performs the steps of that task, and sets it “back to null”. “Perform a microtask checkpoint” does the same for each microtask: “Set the event loop's currently running task to _oldestMicrotask_. Run _oldestMicrotask_. Set the event loop's currently running task back to null.” And “prepare to run script” is to “Add _settings_ to the surrounding agent's event loop's currently running task's script evaluation environment settings object set.”

**The problem.** A checkpoint is not only between two tasks. “Clean up after running script” performs one whenever the JavaScript execution context stack is empty, and that is in the middle of a task when a second listener or a second script follows in it. When a microtask has run there, the currently running task is null for the rest of the task, and the next script has no set to add its settings object to.

**A program.** An event of one task has two listeners, and the first one leaves a microtask:

```js
const log = [];
const { port1, port2 } = new MessageChannel();
port1.addEventListener("message", () => { log.push("first"); Promise.resolve().then(() => log.push("microtask")); });
port1.addEventListener("message", () => log.push("second"));
port1.start();
port2.postMessage(0);
setTimeout(() => console.log(log.join()), 300);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `first,microtask,second`: the second listener runs in the same task, behind the microtask. They were run on Dec 31 2026. The set itself goes from the event loop to “report long tasks” (step 3.3 of the processing model); whether a page that observes long tasks can tell what is in it, nobody has looked at yet.

**What the transcription does.** Behind a microtask the currently running task is what it was before it (`spec-data/html/2026-07/corrections.txt`, `running-task-after-a-checkpoint`), and that is null where the event loop itself performs the checkpoint, between two tasks. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
