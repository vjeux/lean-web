# A promise of Web IDL is a record, and two steps take it for the promise in it

**Section**: Web IDL (Review Draft of September 2026) §3.2.24.1, react to a promise, step 5, and wait for all, step 9.4.

**What the text says.** “`Promise<T>` values are represented as JavaScript PromiseCapability Records” (§3.2.24). To react to one, _promise_, the text says

> 5. Let _constructor_ be _promise_.[[Promise]].[[Realm]].[[Intrinsics]].[[%Promise%]].

and to wait for several of them

> 9.4. Perform PerformPromiseThen(_promise_, _fulfillmentHandler_, _rejectionHandler_).

**The problem.** A promise has no [[Realm]] (ECMA-262 §27.2.6 lists its slots), so step 5 has no meaning, and no reaction to a promise can run. What PerformPromiseThen takes is a promise (§27.2.5.4.1), and it is given the record.

**A program.**

```js
const rs = new ReadableStream({ cancel() { return 1; } });
console.log(await rs.cancel());
```

The steps of `cancel()` react to the promise that the source gives (Streams §4.9.2, ReadableStreamCancel, step 8).

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `undefined`, the value of the promise of that reaction. A pipe that is aborted waits for two promises, and its own is rejected with the reason of the signal in all three. Run on Jan 1 2027.

**What the transcription does.** The function that resolves the promise was made with it, in the same realm, and has a [[Realm]]: step 5 asks that one. Step 9.4 takes the promise in the record. Both are in `spec-data/webidl/2026-09/corrections.txt`, `promise-of-a-capability`, and [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** Not looked for yet.
