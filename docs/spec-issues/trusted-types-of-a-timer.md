# When a timer with a text is asked about

**Section**: HTML (Review Draft of July 2026) §8.7 Timers, “timer initialization steps”, steps 9.8.1 and 9.8.3.

**What the text says.** A timer whose handler is a string asks Trusted Types and the Content Security Policy when it fires, in the task: “Set _handler_ to the result of invoking the get trusted type compliant string algorithm …” (step 9.8.1.4), and “Perform EnsureCSPDoesNotBlockStringCompilation(…). If this throws an exception, catch it, report it for _global_, and abort these steps” (step 9.8.3).

**The problem.** Nothing says what happens when the first of the two throws: no step catches it, and a task has nobody to throw to. And no browser asks there.

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit ask both in the call. In a page with `require-trusted-types-for 'script'`:

```js
setTimeout("f()", 0);   // throws a TypeError, and no timer is set
```

With a default policy its `createScript` is called before `setTimeout()` returns, with `TrustedScript` and `Window setTimeout`; for `setInterval()` once, and not each time. In a page whose policy has `script-src` without `'unsafe-eval'`, `setTimeout("f()", 0)` returns 0 and sets no timer, a violation is reported, and nothing is thrown. Run on Jan 2 2027, all three the same.

**What the transcription does.** As the browsers: both are asked before a timer is set. The corrections are in `spec-data/html/2026-07/corrections.txt`.

**Known elsewhere.** Not looked for yet.
