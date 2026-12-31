# A connection is secure from the moment on at which it is made

**Section**: Fetch (Review Draft of December 2026) §2.6 Connections, “clamp and coarsen connection timing info”, step 2.

**What the text says.** “Return a new connection timing info whose … connection start time is the result of coarsen time given _timingInfo_'s connection start time …, connection end time is the result of coarsen time given _timingInfo_'s connection end time …, secure connection start time is the result of coarsen time given _timingInfo_'s connection end time …”.

**The problem.** The secure connection start time of _timingInfo_, which “record connection timing info” takes such care of, is never read: what a page gets as `secureConnectionStart` is the time at which the connection was made, and not the one at which its handshake began. The steps run as they are.

**A program.** With a server that speaks TLS and says ``` `Timing-Allow-Origin: *` ```:

```js
await fetch(url);
const [entry] = performance.getEntriesByName(url);
console.log(entry.secureConnectionStart === entry.connectEnd);
```

**What browsers do.** Run on Jan 1 2027 for two addresses, `https://127.0.0.1` and `https://localhost`: `false` for both in Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit. Their `secureConnectionStart` is at most a millisecond behind `connectStart`, and `connectEnd` 2 ms and more behind it.

**What the transcription does.** What the text says. No page can see it here yet: nobody has written Resource Timing. When somebody does, the time that was recorded is meant, by vjeux's rule for what is live where all browsers disagree with a text ([DIFFERENCES.md](../../DIFFERENCES.md)), and the correction comes with its entry there.

**Known elsewhere.** Not looked for yet.
