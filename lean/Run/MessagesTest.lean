import Run.TimersTest

/-!
# Programs with messages

What `MessageChannel`, `MessagePort`, `BroadcastChannel` and `window.postMessage` do by the steps of HTML §9.1, §9.3.3, §9.4 and §9.5, and the streams that are sent through them (Streams §8.2). Each test is a program and what
it notes until nothing waits any more, and all three browsers note the same (Chromium 159.0.8154.112, Firefox 162.0.2 and Playwright's build 2413 of WebKit, Jan 1 2027) but where a comment says otherwise. What they do otherwise
is in `docs/disagreements.md`. The suite `idl` asks the compiled program for each by its name (`held/<name>`), for there is no `#guard`.
-/

namespace Run.MessagesTest

open Ecma Run.Interfaces Run.TimersTest

/-- spec 020 FR1, FR5 (HTML §9.4): a message comes in a task of its own, behind the jobs of the script, and those of one port come in their order. A handler that throws doesn't stop the next one: the jobs that it left run, and then the
error is told (Web IDL §3.11, call a user object's operation, and DOM §2.9, inner invoke). Chromium and Firefox tell the error before the jobs. -/
def messages_come_in_order (R : Ready) : Bool := notes R "
  const { port1: a, port2: b } = new MessageChannel(), { port1: c, port2: d } = new MessageChannel();
  b.onmessage = function (e) { note(e.data, this === b, e.target === b, e.isTrusted, e.bubbles, e.cancelable, e.type, '[' + e.origin + e.lastEventId + ']', e.source, e.constructor.name); };
  a.postMessage('first'); Promise.resolve().then(() => { note('job'); a.postMessage('of the job'); }); note('sync');
  d.onmessage = (e) => { note(e.data); Promise.resolve().then(() => note('job', e.data)); if (e.data < 3) c.postMessage(e.data + 1); if (e.data === 2) throw new RangeError('r'); };
  setTimeout(() => { c.postMessage(1); c.postMessage(9); }, 50);"
  ("sync, job, first true true true false false message [] null MessageEvent, of the job true true true false false message [] null MessageEvent, 1, job 1, 9, job 9, 2, job 2, error RangeError, 3, job 3")

/-- spec 020 FR1, FR5 (HTML §9.4.4): a port gives no message before it is started, by `start()` or by setting `onmessage`, and then what has waited comes first. -/
def a_port_waits_until_it_starts (R : Ready) : Bool := notes R "
  const [one, two, three, four] = [1, 2, 3, 4].map(() => new MessageChannel()); one.port2.addEventListener('message', () => note('never')); one.port1.postMessage(1);
  two.port2.addEventListener('message', (e) => note('started', e.data)); two.port1.postMessage(1); two.port1.postMessage(2); two.port2.start(); two.port2.start();
  three.port2.addEventListener('message', (e) => note('later', e.data)); three.port1.postMessage(1); setTimeout(() => { note('start'); three.port2.start(); three.port1.postMessage(2); }, 50);
  setTimeout(() => { four.port1.postMessage(1); four.port2.onmessage = () => note('no'); four.port2.onmessage = (e) => note('another', e.data); }, 100); note(one.port1 === one.port1, one.port1 === one.port2, typeof three.port2.onmessage);"
  "true false object, started 1, started 2, start, later 1, later 2, another 1"

/-- spec 020 FR1, spec 002 FR7 (HTML §9.4.4, `close()`, corrected in docs/spec-issues/close-event-of-a-port.md): what was sent before its sender closed still comes, nothing comes through a channel that is closed, and nobody hears of
it. -/
def closed_ports_are_silent (R : Ready) : Bool := notes R "
  const [one, two, three] = [1, 2, 3].map(() => new MessageChannel()); one.port2.onmessage = (e) => note('one', e.data); one.port1.onmessage = () => note('no'); one.port1.postMessage(1); one.port1.close(); one.port1.postMessage(2);
  one.port2.postMessage(3); two.port2.onmessage = () => note('no'); two.port2.close(); two.port1.postMessage(1); for (const port of [three.port1, three.port2]) { port.addEventListener('close', () => note('close')); port.start(); }
  three.port1.close(); note(one.port1.close());"
  "undefined, one 1"

/-- spec 020 FR1, spec 002 FR7 (HTML §9.4.4, the transfer steps of a `MessagePort`, corrected in docs/spec-issues/ports-on-their-way.md): a port that is sent is a new one where it comes, with the messages that waited and those that come
while it is on its way. The old one gets nothing any more, what it sends is lost, and it can't be sent again. Firefox still gives the old one what came before it was sent, if it was started. -/
def a_port_can_be_sent (R : Ready) : Bool := notes R "
  const { port1: a, port2: b } = new MessageChannel(), { port1: c, port2: d } = new MessageChannel(), { port1: s, port2: t } = new MessageChannel(), { port1: x, port2: y } = new MessageChannel();
  b.onmessage = (e) => { const p = e.ports[0]; note(e.data.p === p, e.ports.length, Object.isFrozen(e.ports), e.ports === e.ports, p === d, p instanceof MessagePort); p.onmessage = (e) => note('through', e.data); setTimeout(() => p.postMessage('back'), 50); };
  d.addEventListener('message', () => note('old')); d.start(); c.postMessage('early'); a.postMessage({ p: d }, [d]); c.postMessage('late'); d.postMessage('lost'); d.onmessage = () => note('old'); d.close(); c.onmessage = (e) => note(e.data);
  for (const f of [() => structuredClone(d, { transfer: [d] }), () => a.postMessage(0, [d])]) { try { f(); note('fine'); } catch (e) { note(e.name); } }
  s.postMessage(1); s.postMessage(2); const clone = structuredClone(t, { transfer: [t] }); s.postMessage(3); setTimeout(() => { clone.onmessage = (e) => note('clone', e.data, e.target === clone, clone !== t); }, 100);
  setTimeout(() => { const { port1: k, port2: l } = new MessageChannel(); x.postMessage('before'); l.onmessage = (e) => { const [p, q] = e.ports; q.onmessage = (e) => note('q', e.data); p.postMessage('after'); }; k.postMessage(null, [x, y]); }, 150);"
  "DataCloneError, DataCloneError, true 1 true true false true, through early, through late, back, clone 1 true true, clone 2 true true, clone 3 true true, q before, q after"

/-- spec 020 FR1, spec 002 FR7 (HTML §9.4.4, the message port post message steps, corrected in docs/spec-issues/target-of-a-message-that-is-being-made.md): a getter of the message can close its ports, start them or send them away, and the
message goes to the port that is on the other side when it is made. Chromium crashes where the getter sends away the port that sends. -/
def a_message_is_made_first (R : Ready) : Bool := notes R "
  const [one, two, three, four, five, six] = [1, 2, 3, 4, 5, 6].map(() => new MessageChannel()); let c; one.port2.onmessage = (e) => note('old', e.data.x);
  one.port1.postMessage({ get x() { c = structuredClone(one.port2, { transfer: [one.port2] }); return 1; } }); setTimeout(() => { c.onmessage = (e) => note('new', e.data.x); }, 50);
  two.port2.onmessage = (e) => note('two', e.data.x); two.port1.postMessage({ get x() { two.port2.close(); return 1; } }); three.port2.onmessage = (e) => note('three', e.data.x); three.port1.postMessage({ get x() { three.port1.close(); return 1; } });
  four.port2.addEventListener('message', (e) => note('four', e.data.x)); four.port1.postMessage({ get x() { four.port2.start(); return 1; } }); five.port2.onmessage = (e) => note('five', e.data.x ?? e.data); five.port1.postMessage({ get x() { five.port1.postMessage(2); return 1; } });
  six.port2.onmessage = () => note('no'); six.port1.postMessage('doomed', [six.port2]); six.port1.postMessage('lost'); try { structuredClone(six.port2, { transfer: [six.port2] }); } catch (e) { note(e.name); }"
  "DataCloneError, four 1, five 2, five 1, new 1"

/-- spec 020 FR1 (HTML §9.4.4, §2.7.7): the forms that `postMessage` takes, what can't be sent, and a buffer that goes over. What fails changes nothing: the port that stood beside it can still be sent. -/
def what_a_message_can_hold (R : Ready) : Bool := notes R "
  const { port1: a, port2: b } = new MessageChannel(), { port1: c } = new MessageChannel(); b.onmessage = (e) => note('got', e.data.byteLength ?? e.data, e.ports.length);
  for (const all of [[() => 1], [Symbol()], [0, [a]], [0, [c, c]], [0, [{}]], [0, [1]], [() => 1, [c]], [], [0, { transfer: 5 }], [0, { transfer: null }], [0, { transfer: [a] }]]) { try { a.postMessage(...all); note('fine'); } catch (e) { note(e.name); } }
  a.postMessage(1, undefined); a.postMessage(2, null); a.postMessage(3, {}); a.postMessage(4, { transfer: undefined }); a.postMessage(5, []); a.postMessage(6, new Set([c])); const buffer = new ArrayBuffer(3); a.postMessage(buffer, [buffer]); note(buffer.byteLength);
  for (const f of [() => new MessagePort(), () => MessageChannel(), () => MessageChannel.prototype.port1, () => MessagePort.prototype.start(), () => a.postMessage.call(window, 1)]) { try { f(); note('fine'); } catch (e) { note(e.name); } }"
  ("DataCloneError, DataCloneError, DataCloneError, DataCloneError, DataCloneError, TypeError, DataCloneError, TypeError, TypeError, TypeError, DataCloneError, 0, TypeError, TypeError, TypeError, TypeError, TypeError, " ++
    "got 1 0, got 2 0, got 3 0, got 4 0, got 5 0, got 6 1, got 3 0")

/-- spec 020 FR1, spec 002 FR7 (Streams §8.2, HTML §9.4.4, disentangle, corrected in docs/spec-issues/ports-that-are-disentangled-twice.md): streams that are sent go on through a channel of their own, with their chunks, their end and
their error. -/
def streams_can_be_sent (R : Ready) : Bool := notes R "
  const sent = (s) => structuredClone(s, { transfer: [s] }), { port1: a, port2: b } = new MessageChannel(); (async () => {
    const s = new ReadableStream({ start(c) { c.enqueue('x'); c.enqueue({ y: 1 }); c.close(); } }), t = sent(s); note(s.locked, t.locked); for await (const x of t) note(x.y ?? x); note('end');
    const w = sent(new WritableStream({ write(x) { note('write', x); }, close() { note('close'); } })).getWriter(); w.write(1); w.write(2); await w.close(); await new Promise((r) => setTimeout(r, 50));
    const u = sent(new TransformStream({ transform(x, c) { c.enqueue(x * 2); } })), k = u.writable.getWriter(), r = u.readable.getReader(); k.write(4); note((await r.read()).value); k.close(); note((await r.read()).done);
    try { await sent(new ReadableStream({ start(c) { c.error(new TypeError('no')); } })).getReader().read(); } catch (e) { note(e.name, e.message); }
    b.onmessage = async (e) => { for await (const x of e.data) note('through a port', x); }; const v = new ReadableStream({ start(c) { c.enqueue('z'); c.close(); } }); a.postMessage(v, [v]); })();"
  "true false, x, 1, end, write 1, write 2, close, 8, true, TypeError no, through a port z"

/-- spec 020 FR1 (HTML §9.5): a message on a `BroadcastChannel` comes to the others with its name that are there when it is sent, in the order in which they were made, each in a task of its own and with its own copy. One that is closed
can't send, and gets nothing, also if it is closed while the message is on its way. -/
def channels_of_a_name (R : Ready) : Bool := notes R "
  const [a, b, c, d] = ['n', 'n', 'n', 'm'].map((name) => new BroadcastChannel(name)); for (const [name, x] of Object.entries({ a, b, c, d })) x.onmessage = (e) => note(name, e.data, e.origin === origin, e.source, e.ports.length, e.target === x);
  c.postMessage(1); a.postMessage(2); const late = new BroadcastChannel('n'); late.onmessage = (e) => { note('late', e.data); c.close(); }; b.postMessage(3); note(a.name, d.name);
  setTimeout(() => { a.postMessage(4); a.close(); b.postMessage(5); for (const f of [() => a.postMessage(1), () => b.postMessage(() => 1), () => b.postMessage(), () => new BroadcastChannel(), () => BroadcastChannel('n')]) { try { f(); note('fine'); } catch (e) { note(e.name); } } }, 50);
  setTimeout(() => { const [p, q, r] = ['q', 'q', 'q'].map((name) => new BroadcastChannel(name)); q.onmessage = (e) => { note(e.data[0]); e.data[0] = 9; }; r.onmessage = (e) => note(e.data[0]); p.postMessage(new Uint8Array([1])); }, 100);
  const V = newRealm(), e = new V.BroadcastChannel('o'); e.onmessage = (x) => note(x instanceof V.MessageEvent, x.data instanceof V.Object); setTimeout(() => new BroadcastChannel('o').postMessage({}), 150);"
  ("n m, a 1 true null 0 true, b 1 true null 0 true, b 2 true null 0 true, c 2 true null 0 true, a 3 true null 0 true, c 3 true null 0 true, late 3, InvalidStateError, DataCloneError, TypeError, TypeError, TypeError, " ++
    "b 4 true null 0 true, late 4, late 5, 1, 1, true true")

/-- spec 020 FR1 (HTML §9.3.3): a message to a window says who sent it and from where, and comes only if the window has the origin that the sender means. -/
def a_window_gets_messages (R : Ready) : Bool := notes R "
  onmessage = function (e) { note(e.data, this === window, e.origin === origin, e.source === window, e.ports.length, e.isTrusted, e.lastEventId === ''); }; postMessage('any', '*'); postMessage('lost', 'https://a.example/'); postMessage('the same', '/'); postMessage('ours', origin);
  postMessage('without'); postMessage('in options', { targetOrigin: '*' }); note('sync'); const { port1: a, port2: b } = new MessageChannel(); postMessage('with a port', '*', [b]);
  for (const all of [[0, 'nonsense'], [0, 'https://['], [0, { targetOrigin: 'nonsense' }], [0, '*', [{}]], [() => 1, '*'], []]) { try { postMessage(...all); note('fine'); } catch (e) { note(e.name); } }
  const V = newRealm(); V.onmessage = (e) => { note(e instanceof V.MessageEvent, e.source === window, e.data.list instanceof V.Array); const p = e.data.p; note(p instanceof V.MessagePort, e.ports[0] === p); p.onmessage = (e) => { note(e.data); p.postMessage('back'); }; };
  setTimeout(() => { const { port1: c, port2: d } = new MessageChannel(); V.postMessage({ list: [1], p: d }, '*', [d]); c.onmessage = (e) => note(e.data); c.postMessage('there'); }, 50);"
  ("sync, SyntaxError, SyntaxError, SyntaxError, DataCloneError, DataCloneError, TypeError, any true true true 0 true true, the same true true true 0 true true, ours true true true 0 true true, " ++
    "without true true true 0 true true, in options true true true 0 true true, with a port true true true 1 true true, true true true, true true, there, back")

/-- spec 020 FR1 (HTML §9.1): an event that a program makes has what it says, and `initMessageEvent` changes all of it, but not while the event is on its way. -/
def events_of_messages_can_be_made (R : Ready) : Bool := notes R "
  const { port1: a } = new MessageChannel(), V = newRealm(), all = (e) => note(e.type, e.bubbles, e.cancelable, e.data, e.origin, e.lastEventId, e.source === null, e.ports.length); all(new MessageEvent('m'));
  const e = new MessageEvent('m', { data: 1, origin: 'o', lastEventId: 'i', source: a, ports: [a], bubbles: true }); all(e); note(e.source === a, e.ports[0] === a, Object.isFrozen(e.ports), e.ports === e.ports, e.isTrusted);
  const t = new EventTarget(); t.addEventListener('m', () => { e.initMessageEvent('n', false, false, 2); all(e); }); t.dispatchEvent(e); e.initMessageEvent('n', true, true, 2, 'p', 'j', window, [a, a]); all(e); note(e.source === window); e.initMessageEvent('k'); all(e);
  for (const source of [V, undefined, 5, {}, document]) { try { note(new MessageEvent('m', { source }).source === source); } catch (x) { note(x.name); } } try { new MessageEvent('m', { ports: [1] }); } catch (x) { note(x.name); }"
  ("m false false null   true 0, m true false 1 o i false 1, true true true true false, m true false 1 o i false 1, n true true 2 p j false 2, true, k false false null   true 0, " ++
    "true, false, TypeError, TypeError, TypeError, TypeError")

def all : List (String × (Ready → Bool)) := [
    ("messages_come_in_order", messages_come_in_order), ("a_port_waits_until_it_starts", a_port_waits_until_it_starts), ("closed_ports_are_silent", closed_ports_are_silent), ("a_port_can_be_sent", a_port_can_be_sent),
    ("a_message_is_made_first", a_message_is_made_first), ("what_a_message_can_hold", what_a_message_can_hold), ("streams_can_be_sent", streams_can_be_sent), ("channels_of_a_name", channels_of_a_name),
    ("a_window_gets_messages", a_window_gets_messages), ("events_of_messages_can_be_made", events_of_messages_can_be_made)]

end Run.MessagesTest
