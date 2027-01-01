# A promise that is resolved in a job asks for the incumbent settings object, and there is none

**Section**: HTML (Review Draft of July 2026) §8.1.6.6.6 HostMakeJobCallback, step 1, with §8.1.3.3.2 Incumbent, step 2.1, beside ECMA-262 §27.2.1.3 CreateResolvingFunctions.

**What the text says.** HostMakeJobCallback begins with “Let _incumbentSettings_ be the incumbent settings object.” Where no script is on the stack and no callback runs, the algorithm for that one asserts that its backup stack is not empty, and a note says: “This assert would fail if you try to obtain the incumbent settings object from inside an algorithm that was triggered neither by calling scripts nor by Web IDL invoking a callback.”

**The problem.** ECMA-262 calls HostMakeJobCallback there. When a handler of a promise returns an object with a method `then`, the job that ran the handler resolves the next promise with it, after the handler has returned, and that makes a job callback of its `then`. No script is on the stack any more. So the assertion fails for the plainest use of promises.

**A program.**

```js
Promise.resolve().then(() => Promise.resolve(1)).then(console.log);
```

**What browsers do.** All log `1`. What they take for the incumbent settings object shows where the `then` is a function that asks for it, `postMessage` of a third window that is bound to its arguments; the event's `source` is the window of the incumbent settings object (§9.3.3). Two frames A and C and the page around them, where a script of A calls `Promise.resolve().then(() => ({ then: C.postMessage.bind(C, 0, "*", []) }))`:

| Browser | `source` |
|---|---|
| Chromium 159.0.8154.112 | the page around the frames |
| Firefox 162.0.2 | no event comes |
| Playwright's build 2413 of WebKit | C |

They were run on Jan 1 2027. WebKit gives C also where a script of A resolves the promise itself, and Firefox gives A there.

**What the transcription does.** Where there is no incumbent settings object, it is the current one: that of the function that resolves the promise (`spec-data/html/2026-07/corrections.txt`, `no-incumbent-in-a-promise-job`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
