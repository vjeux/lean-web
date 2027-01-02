# Steps in parallel change a stream

**Section**: Fetch (Review Draft of December 2026) §5.2 BodyInit unions, “extract a body with type”, step 12, and §4.7 HTTP-network fetch, step 18, beside HTML §8.1.7.2 and Streams §9.1.

**What the text says.** “If _action_ is non-null, then run these steps in parallel: … Whenever one or more bytes are available and _stream_ is not errored, enqueue the result of creating a `Uint8Array` from the available bytes into _stream_. When running _action_ is done, close _stream_.” And where a response comes from the network, steps in parallel close its stream, or error it.

**The problem.** A read request can wait for the stream, as it does in `new Response("a").text()`. “Enqueue” and “close” settle its promise, and a promise with a handler queues a microtask for it. “Queue a microtask” asserts: “there is a surrounding agent. I.e., this algorithm is not called while in parallel.” Nor is there a realm for the `Uint8Array`.

**A program.**

```js
new Response("a").text().then(console.log);
```

Read as written it ends at that assertion.

**What browsers do.** None stops. When the promise settles shows that Chromium 159.0.8154.112 and Firefox 162.0.2 go through a task: a message that was posted before and a timer of 0 ms come first. In Playwright's build 2413 of WebKit `text()` settles before either of them, with no task in between. Run on Jan 2 2027 with `text()`, `json()`, `bytes()` and bodies from a string, bytes, `URLSearchParams` and `FormData`. A reader of the same stream has its first chunk at once in Chromium and WebKit, and after a task in Firefox.

**What the transcription does.** What steps in parallel do to a stream they do in a task on the networking task source, for the global object of the stream's realm, as Fetch does itself where a response is pulled (§4.7, step 12: “Queue a fetch task …”). Four corrections in `spec-data/fetch/2026-12/corrections.txt`.

**Known elsewhere.** Not looked for yet.
