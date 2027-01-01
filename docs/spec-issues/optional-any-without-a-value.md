# An argument of the type `any` that nobody gives, and the steps use it

**Section**: Streams (Review Draft of August 2026) §4.2.4 `cancel()`, §4.3.3 `cancel()`, §4.6.3 `enqueue()` and `error()`, §4.7.3 `error()`, §5.2.4 `abort()`, §5.3.3 `abort()` and `write()`, §5.4.3 `error()`, §6.3.3 `enqueue()` and `error()`, beside Web IDL §3.7.7.

**What the text says.** Eleven methods have an argument `optional any` without a default value, as in

```
Promise<undefined> cancel(optional any reason);
```

and their steps pass it on without asking for it: “Return ! ReadableStreamCancel(this, _reason_)”.

**The problem.** When a program calls `cancel()`, the overload resolution algorithm makes “the special value “missing”” of the argument (Web IDL §3.6), which is no value of the language. The steps would give it to the underlying source, or reject a promise with it. Where Web IDL calls a callback with it, it becomes *undefined* again; where the steps enqueue it, reject a promise or store an error, nothing does that.

**A program.**

```js
const reader = new ReadableStream({ start(c) { c.enqueue(); c.error(); } }).getReader();
reader.read().catch((e) => console.log(e));
new ReadableStream({ cancel(reason) { console.log(reason); } }).cancel();
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `undefined` twice, and take *undefined* in all eleven places. Run on Jan 1 2027.

**What the transcription does.** The argument is *undefined* when it isn't given, in `spec-data/streams/2026-08/corrections.txt`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists it. DOM's `abort(optional any reason)` needs nothing of the kind: “signal abort” asks whether there is a reason (DOM §3.2), and so do the WebAssembly JavaScript Interface's `Table` and `Global`.

**Known elsewhere.** Not looked for yet.
