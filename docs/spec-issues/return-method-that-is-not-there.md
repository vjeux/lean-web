# Closing an async iterator asks a Completion Record whether it is undefined

**Section**: Web IDL (Review Draft of September 2026) §3.2.22.1 Iterating async sequences, to close an `async iterator<T>`, step 5.

**What the text says.** Step 3 sets _returnMethod_ to GetMethod(_iteratorObj_, *"return"*), without `?`, for step 4 asks whether it is an abrupt completion. Step 5 returns a promise resolved with *undefined* if _returnMethod_ is *undefined*, and step 6 calls _returnMethod_.[[Value]].

**The problem.** _returnMethod_ is a Completion Record all the way, so step 5 never holds. For an iterator without a `return` method step 6 then calls *undefined*, and the promise is rejected with a *TypeError*.

**A program.**

```js
const iterable = { [Symbol.asyncIterator]: () => ({ next: async () => ({ value: 1, done: false }) }) };
ReadableStream.from(iterable).cancel().then(() => console.log("resolved"), (error) => console.log(error.name));
```

**What browsers do.** Firefox 162.0.2 and WebKit 27.2 print `resolved`, and WPT asserts it (`streams/readable-streams/from.any.js`, “cancel() resolves when return() method is missing”). Chromium 159.0.8154.112 has no `ReadableStream.from`. They were run on Jan 1 2027.

**What the transcription does** (`spec-data/webidl/2026-09/corrections.txt`, `return-method-that-is-not-there`). Step 5 asks for _returnMethod_.[[Value]], as step 6 does. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported. The living standard has the same words on Jan 1 2027.
