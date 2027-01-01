# A port tells the other side that it was closed

**Section**: HTML (Review Draft of July 2026) §9.4.4, disentangle, step 4.

**What the text says.** “Fire an event named `close` at _otherPort_.” A `MessagePort` has an `onclose` for it.

**The problem.** No browser does, and web-platform-tests assert that there is neither: `webmessaging/message-channels/historical.any.js` has “MessagePort should not have an onclose event handler IDL attribute” and “No close event should be fired when an entangled port is closed”.

**A program.**

```js
const { port1, port2 } = new MessageChannel();
port1.addEventListener("close", () => console.log("close"));
port1.start();
port2.close();
console.log("onclose" in MessagePort.prototype);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `false` and nothing else. Run on Jan 1 2027.

**What the transcription does.** The step is left out (`spec-data/html/2026-07/corrections.txt`, `close-event-of-a-port`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it. `onclose` stays, as the IDL declares it: [docs/disagreements.md](../disagreements.md) has it among the members that no browser has.

**Known elsewhere.** Not looked for yet.
