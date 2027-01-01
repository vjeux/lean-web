# Seven places in Streams that ask for something that isn't there

**Section**: Streams (Review Draft of August 2026) §4.2.5, §4.5.3, §4.7.3, §4.8.3, §4.9.5 and §9.1.1.

**What the text says.** Seven places have a name, a slot or a value that the steps around them don't have. Each is read as those have it.

| Section, and where in it | What is there | What is read | What shows it |
|---|---|---|---|
| §4.2.5, get the next iteration result, step 5 | “Perform ! ReadableStreamDefaultReaderRead(this, _readRequest_)” | _reader_ | the steps are given a stream and an iterator, and are no method, so that nothing is *this*; step 1 takes the iterator's reader |
| §4.5.3, `read(view, options)`, step 2 | _view_.[[ViewedArrayBuffer]].[[ByteLength]] | [[ArrayBufferByteLength]] | an `ArrayBuffer` has its length there (ECMA-262 §25.1.6); [[ByteLength]] is a slot of its views |
| §4.7.3, `enqueue(chunk)`, step 2 | the same of _chunk_ | the same | the same |
| §4.8.3, `respond(bytesWritten)`, step 2 | this.[[view]].[[ArrayBuffer]] | [[ViewedArrayBuffer]] | a view has its buffer there (ECMA-262 §10.4.5, §25.3.5), and step 4 says so |
| §4.8.3, `respond(bytesWritten)`, step 4 | [[ByteLength]] of a buffer | [[ArrayBufferByteLength]] | as in `read` |
| §4.9.5, ReadableByteStreamControllerRespondWithNewView, step 8 | the same | the same | as in `read` |
| §9.1.1, set up with byte reading support, steps 3 and 3.1 | “Let _cancelAlgorithmWrapper_ be an algorithm that runs these steps:”, and the result of running _cancelAlgorithm_ | both are given _reason_ | “set up” of a `ReadableStream` and of a `TransformStream` have it so, and Fetch gives an algorithm that takes the reason (Fetch §4.7) |

**The problem.** Read as written, `for await` over a stream stops at its first chunk, and so does every byte stream that is read or filled. `cancel()` of a response's body would abort the fetch without saying why.

**A program.**

```js
for await (const chunk of new ReadableStream({ start(c) { c.enqueue(1); c.close(); } })) console.log(chunk);
const source = { type: "bytes", pull(c) { c.byobRequest.view[0] = 7; c.byobRequest.respond(1); } };
console.log((await new ReadableStream(source).getReader({ mode: "byob" }).read(new Uint8Array(4))).value);
```

**What browsers do.** Run on Jan 1 2027 in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, all three the same:

- The program logs `1` and a `Uint8Array` with the one byte 7, whose buffer has 4 bytes.
- `read()` with a view of no bytes is rejected with a *TypeError*, and `enqueue()` of one throws a *TypeError*.
- `respond()` of a request whose buffer was transferred throws a *TypeError*.
- `respondWithNewView()` with four bytes of a buffer of eight throws a *RangeError*, where the view that was asked for has a buffer of four.

**What the transcription does.** Each place has its correction in `spec-data/streams/2026-08/corrections.txt` under the name of this page. [DIFFERENCES.md](../../DIFFERENCES.md) lists them.

**Known elsewhere.** Not looked for yet.
