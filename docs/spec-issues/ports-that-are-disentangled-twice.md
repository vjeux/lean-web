# The two sides of a stream that is sent both disentangle their ports

**Section**: HTML (Review Draft of July 2026) §9.4.4, disentangle, steps 1 and 2, beside Streams §8.2, SetUpCrossRealmTransformReadable and SetUpCrossRealmTransformWritable.

**What the text says.** The disentangle steps let _otherPort_ be “the `MessagePort` which _initiatorPort_ was entangled with”, and “Assert: _otherPort_ exists.”

**The problem.** Streams sends a stream through a channel of two ports. The writable side's close algorithm posts `"close"` and disentangles its port. When that message comes, the readable side closes its stream and disentangles its own port, and by then there is no other port. The same happens with an error that is posted and with a stream that is canceled. So the assertion is wrong for every stream that is sent and ends.

**A program.**

```js
const stream = new ReadableStream({ start(controller) { controller.enqueue("x"); controller.close(); } });
const clone = structuredClone(stream, { transfer: [stream] });
for await (const chunk of clone) console.log(chunk);
console.log("end");
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `x` and `end`. Run on Jan 1 2027.

**What the transcription does.** The steps end where there is no other port (`spec-data/html/2026-07/corrections.txt`, `ports-that-are-disentangled-twice`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
