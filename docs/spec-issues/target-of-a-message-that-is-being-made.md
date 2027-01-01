# The target of a message is looked up before the message is made

**Section**: HTML (Review Draft of July 2026) §9.4.4, `postMessage()` of a `MessagePort`, step 1 of both forms, and the message port post message steps, steps 5 to 7.

**What the text says.** `postMessage()` first lets _targetPort_ be the port with which this is entangled. Then step 5 of the message port post message steps serializes the message, and step 7 adds a task to the port message queue of _targetPort_.

**The problem.** Serializing a message runs its getters, and these can change who is on the other side: they can close either port, and send either one away. _targetPort_ isn't asked for again, so the message goes to a port that is closed or gone.

**A program.**

```js
const { port1: a, port2: b } = new MessageChannel();
let c;
b.onmessage = () => console.log("old");
a.postMessage({ get x() { c = structuredClone(b, { transfer: [b] }); return 1; } });
c.onmessage = () => console.log("new");
```

By the text it logs `old`.

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log `new`. They log nothing where the getter closes `b`, and nothing where it closes `a`. Where it sends `a` away, Firefox and WebKit let the message get lost, and the page of Chromium crashes; web-platform-tests have a test for that (`webmessaging/message-channels/transfer-source-port-during-serialization.any.js`), which leaves open what becomes of the message. Run on Jan 1 2027.

**What the transcription does.** Step 6 asks once more which port _sourcePort_ is entangled with (`spec-data/html/2026-07/corrections.txt`, `target-of-a-message-that-is-being-made`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
