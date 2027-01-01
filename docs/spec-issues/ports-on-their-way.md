# A port that is sent goes on as if it were still there until it has come

**Section**: HTML (Review Draft of July 2026) §9.4.4, the transfer steps of a `MessagePort`, steps 1 to 4, and its transfer-receiving steps, steps 2 and 3.

**What the text says.** The transfer steps set the has been shipped flags, note the port's port message queue and the port on the other side, and leave both as they are. The transfer-receiving steps run in the task of the message that carries the port: “Move all the tasks that are to fire `message` events in _dataHolder_.[[PortMessageQueue]] to the port message queue of _value_, if any, leaving _value_'s port message queue in its initial disabled state”, and then entangle the other side with the new port, which “will disentangle _dataHolder_.[[RemotePort]] from the original port that was transferred”.

**The problem.** Between the two the old port has its queue and is entangled with the other side. It's only marked as detached (§2.7.7, step 5.5.5), and nothing that sends, starts or closes a port asks for that. So:

- a message that waits at the old port, or comes while the new one is on its way, fires its event at the old port, if that is started; and `start()` and `onmessage` still start it;
- what the old port sends still arrives, until the new one is there;
- if the message that carries the port never comes, because nobody listens there, the old port goes on as if it had never been sent;
- `close()` of the old port ends the channel, and the new port has nobody on the other side.

**A program.**

```js
const { port1: a, port2: b } = new MessageChannel(), { port1: c, port2: d } = new MessageChannel();
b.addEventListener("message", (event) => console.log("old", event.data));
b.start();
c.postMessage(null, [b]);
a.postMessage(1);
```

By the text it logs `old 1`, since nobody takes the message that carries `b`.

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit log nothing. They agree in the other three, too: a port that was sent and then gets `start()` or an `onmessage` gives nothing, what it sends is lost, and its `close()` leaves the new port's channel as it is. A message that is sent while the port is on its way comes at the new one. Run on Jan 1 2027. In one thing they differ: what had come to a started port before it was sent goes to the old port in Firefox, and along with it in the others.

**What the transcription does.** Step 2 of the transfer steps puts a port in the old one's place that no program can reach. It has the messages and the other side of the channel from then on, and the transfer-receiving steps take both from it (`spec-data/html/2026-07/corrections.txt`, `ports-on-their-way`; `WhatGoesOnItsWay` in `messages.notation`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.
