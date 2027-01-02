import Run.Interfaces

/-!
# Programs with streams

What scripts do with the streams of the Streams Standard, once their promise jobs have run: each test is a program and what it notes, which is what Chromium, Firefox and WebKit note, in the same order (Jan 1 2027;
`ReadableStream.from` is not in Chromium, and in Firefox one job of two that don't wait for each other comes later in the first). An *undefined* in a note is nothing there. The suite `idl` asks the compiled program for
each test by its name (`held/<name>`), so there is no `#guard`.
-/

namespace Run.StreamsTest

open Ecma Run.Interfaces

/-- What a script has in the list `log` when all of its microtasks have run, in a new window. -/
def noted (R : Ready) (source : String) : Except String String := do
  let r ← (Live.new R "Window").mapError (·.why)
  let (_, _, r) ← (r.run R ("const log = [], note = (...all) => log.push(all.join(' '));" ++ source)).mapError (·.why)
  match ← (r.run R "log.join(', ')").mapError (·.why) with
  | (_, .str s, _) => return Host.Test.textOf s
  | _ => throw "no String"

def notes (R : Ready) (source expected : String) : Bool := match noted R source with
  | .ok given => given == expected
  | .error _ => false

/-- The same when nothing waits any more: behind the tasks that come of the script, too. -/
def notesInTheEnd (R : Ready) (source expected : String) : Bool :=
  match runScripts R "Window" ["const log = [], note = (...all) => log.push(all.join(' '));" ++ source, "print(log.join(', '))"] with
  | ([given], none) => given == expected
  | _ => false

/-- spec 020 FR1, spec 002 FR7 (Streams §4, Web IDL §3.2.24.1): chunks come in the order in which they were enqueued, the last read and `closed` say that the stream has ended, and what `cancel` gives is not what the source
gives: a promise that reacts to the source's. -/
def a_stream_is_read_to_its_end (R : Ready) : Bool := notes R "
  const rs = new ReadableStream({ start(c) { c.enqueue('a'); c.enqueue('b'); note('desired', c.desiredSize); c.close(); } });
  const reader = rs.getReader();
  reader.read().then(({ value, done }) => { note(value, done); return reader.read(); }).then(({ value, done }) => { note(value, done); return reader.read(); }).then(({ value, done }) => note(value, done));
  reader.closed.then(() => note('closed', rs.locked));
  new ReadableStream({ cancel(reason) { note('cancel', reason); return 5; } }).cancel('why').then((value) => note('canceled', value));"
  "desired -1, cancel why, a false, closed true, canceled , b false,  true"

/-- spec 020 FR1 (Streams §4.9.1, ReadableStreamPipeTo): a pipe writes each chunk and then closes its sink, takes an error of either side to the other one, and a transform stands between two pipes. -/
def pipes_and_transforms (R : Ready) : Bool := notes R "
  const source = (...chunks) => new ReadableStream({ start(c) { for (const x of chunks) c.enqueue(x); c.close(); } });
  const sink = () => new WritableStream({ write(x) { note('write', x); }, close() { note('close'); }, abort(e) { note('abort', e); } });
  const twice = () => new TransformStream({ transform(x, c) { c.enqueue(x + x); }, flush(c) { c.enqueue('end'); } });
  (async () => {
    await source('a', 'b').pipeTo(sink()); note('done');
    await source('c').pipeThrough(twice()).pipeTo(sink()); note('done');
    await new ReadableStream({ start(c) { c.error('E'); } }).pipeTo(sink()).catch((e) => note('rejected', e));
    await source('d').pipeThrough(new TransformStream({ transform() { throw 'T'; } })).pipeTo(sink()).catch((e) => note('rejected', e));
    await new ReadableStream({ cancel(e) { note('cancel', e); } }).pipeTo(new WritableStream({ start(c) { c.error('S'); } })).catch((e) => note('rejected', e));
  })();"
  "write a, write b, close, done, write cc, write end, close, done, abort E, rejected E, abort T, rejected T, cancel S, rejected S"

/-- spec 020 FR1, spec 002 FR7 (Streams §4.9.1, step 14.1; Web IDL §3.2.24.1, wait for all): a signal aborts both sides, and the pipe's promise waits for both and has the signal's reason. -/
def a_pipe_is_aborted (R : Ready) : Bool := notes R "
  const controller = new AbortController();
  new ReadableStream({ cancel(r) { note('cancel', r); } }).pipeTo(new WritableStream({ abort(r) { return Promise.resolve().then(() => note('abort', r)); } }), { signal: controller.signal }).then(() => note('fulfilled'), (e) => note('rejected', e));
  controller.abort('R');"
  "cancel R, abort R, rejected R"

/-- spec 020 FR1, spec 002 FR7 (Streams §4.2.5, Web IDL §2.5.10, §3.7.10): `for await` goes through the chunks to the end, and cancels the stream when it is left before that, unless it is told not to. `from` makes a stream of
what can be iterated. -/
def a_stream_is_iterated (R : Ready) : Bool := notes R "
  const source = () => new ReadableStream({ start(c) { c.enqueue('a'); c.enqueue('b'); c.close(); }, cancel(r) { note('cancel', r); } });
  (async () => {
    for await (const x of source()) note(x);
    const open = new ReadableStream({ start(c) { c.enqueue('c'); }, cancel(r) { note('cancel', r); } });
    for await (const x of open) { note(x); break; }
    const kept = new ReadableStream({ start(c) { c.enqueue('d'); }, cancel(r) { note('cancel', r); } });
    for await (const x of kept.values({ preventCancel: true })) { note(x); break; }
    note(open.locked, kept.locked);
    for await (const x of ReadableStream.from(['e', Promise.resolve('f')])) note(x);
  })();"
  "a, b, c, cancel , d, false false, e, f"

/-- spec 020 FR1, spec 002 FR7 (Streams §4.5 to §4.8): a request is filled by the source, in the buffer of whoever reads, in one that the stream allocates, or from what was enqueued; and what no request can have is an
error. -/
def byte_streams_are_filled_and_read (R : Ready) : Bool := notes R "
  const name = (f) => { try { f(); return 'no error'; } catch (e) { return e.name; } };
  (async () => {
    const pulled = new ReadableStream({ type: 'bytes', pull(c) { const { view } = c.byobRequest; view[0] = 7; c.byobRequest.respond(1); } });
    const { value } = await pulled.getReader({ mode: 'byob' }).read(new Uint8Array(4));
    note(value, value.buffer.byteLength);
    const allocated = new ReadableStream({ type: 'bytes', autoAllocateChunkSize: 3, pull(c) { note(c.byobRequest.view.byteLength); c.byobRequest.view[1] = 9; c.byobRequest.respond(2); } });
    note((await allocated.getReader().read()).value);
    const queued = new ReadableStream({ type: 'bytes', start(c) { note(name(() => c.enqueue(new Uint8Array(0)))); c.enqueue(new Uint8Array([1, 2, 3])); c.close(); } }).getReader({ mode: 'byob' });
    note(await queued.read(new Uint8Array(0)).catch((e) => e.name));
    for (let i = 0; i < 3; i++) { const { value, done } = await queued.read(new Uint8Array(2)); note(value, done); }
    const other = new ReadableStream({ type: 'bytes', pull(c) { note(name(() => c.byobRequest.respondWithNewView(new Uint8Array(new ArrayBuffer(8), 0, 4)))); c.error('E'); } });
    note(await other.getReader({ mode: 'byob' }).read(new Uint8Array(4)).catch((e) => e));
  })();"
  "7 4, 3, 0,9, TypeError, TypeError, 1,2 false, 3 false,  true, RangeError, E"

/-- spec 020 FR1 (Streams §4.9.1, ReadableStreamTee): both branches have all chunks, and the source is canceled when both are. -/
def a_stream_is_teed (R : Ready) : Bool := notes R "
  (async () => {
    const [x, y] = new ReadableStream({ start(c) { c.enqueue('a'); c.enqueue('b'); c.close(); } }).tee();
    for await (const chunk of x) note('x', chunk);
    for await (const chunk of y) note('y', chunk);
    const [u, v] = new ReadableStream({ cancel(reasons) { note('cancel', reasons.join()); } }).tee();
    u.cancel(1); await null; note('one'); v.cancel(2);
  })();"
  "x a, x b, y a, y b, one, cancel 1,2"

/-- spec 020 FR1 (Streams §5): a writer's desired size goes down with each chunk and up when it is written, an abort signals the write that is going on and rejects what waits. -/
def a_writer_writes (R : Ready) : Bool := notes R "
  (async () => {
    const writer = new WritableStream({ write(x, c) { note('write', x, c.signal.aborted); } }, new CountQueuingStrategy({ highWaterMark: 2 })).getWriter();
    note(writer.desiredSize); writer.write(1); note(writer.desiredSize); await writer.write(2); note(writer.desiredSize);
    await writer.close(); note('closed', writer.desiredSize);
    const slow = new WritableStream({ write(x, c) { c.signal.onabort = () => note('signal', c.signal.reason); return new Promise((done) => { c.signal.addEventListener('abort', done); }); }, abort(r) { note('abort', r); } }).getWriter();
    slow.closed.catch((e) => note('closed', e)); slow.write(1).then(() => note('written')); slow.write(2).catch((e) => note('write', e));
    await null; await null;
    await slow.abort('R'); note('aborted');
  })();"
  "2, 1, write 1 false, write 2 false, 2, closed 0, signal R, abort R, written, write R, aborted, closed R"

/-- spec 020 FR1, spec 002 FR7 (HTML §8.1.7.2; Streams §4.9.1, `tee`): a chunk that is copied in a microtask is of the realm of the stream, also when the page's own realm has nothing to do with it. -/
def steps_of_microtasks_have_a_realm (R : Ready) : Bool := notes R "
  const other = newRealm();
  const [x, y] = new other.ReadableStream({ type: 'bytes', start(c) { c.enqueue(new other.Uint8Array([1])); c.close(); } }).tee();
  Promise.all([x, y].map((one) => one.getReader().read())).then((all) => all.forEach(({ value }) => note(value instanceof other.Uint8Array)));"
  "true, true"

/-- spec 020 FR1, spec 002 FR7 (Fetch §5.2, extract a body with type, steps 10 and 12; §5.3): the bytes of a body go into its stream in a task, as Chromium, Firefox and WebKit give each of these. -/
def a_body_has_its_bytes (R : Ready) : Bool := notesInTheEnd R "
  (async () => {
    note(await new Response('ab').text(), await new Response(new Uint8Array([97, 255])).text() === 'a\\ufffd', await new Response(new URLSearchParams({ a: 'b c' })).text());
    note(JSON.stringify(await new Response('[1]').json()), (await new Response('ab').arrayBuffer()).byteLength, await new Response('').text() === '');
    note(await new Request('http://a/', { method: 'POST', body: 'x' }).text());
    const reader = new Response('ab').body.getReader(), one = await reader.read(), two = await reader.read(); note(one.value.length, one.done, two.done);
  })();"
  "ab true a=b+c, [1] 2 true, x, 2 false true"

/-- spec 020 FR1, spec 002 FR7 (HTML §8.1.6.6.6, HostMakeJobCallback, step 1): the handler of a promise gives another promise, for which no script and no callback runs. -/
def a_handler_gives_a_promise (R : Ready) : Bool := notes R "
  Promise.resolve(1).then((x) => Promise.resolve(x + 1)).then(note);
  (async () => { await null; return { then(f) { f(3); } }; })().then(note);"
  "3, 2"

/-- spec 020 FR1, spec 002 FR7 (Streams §4.2.4, §4.3.3, §4.6.3, §5.2.4, §5.3.3, §6.3.3; Web IDL §3.6): an argument of the type `any` that nobody gives is *undefined* for a source, a sink, a chunk and a stored error. -/
def what_nobody_gives_is_undefined (R : Ready) : Bool := notes R "
  const shown = (x) => x === undefined ? 'undefined' : 'another';
  (async () => {
    new ReadableStream({ cancel(...all) { note('cancel', shown(all[0])); } }).cancel();
    new ReadableStream({ type: 'bytes', cancel(...all) { note('cancel', shown(all[0])); } }).getReader().cancel();
    await new WritableStream({ write(...all) { note('write', shown(all[0])); } }).getWriter().write();
    const writer = new WritableStream({ abort(...all) { note('abort', shown(all[0])); } }).getWriter();
    writer.closed.catch((e) => note('closed', shown(e))); writer.ready.catch(() => {});
    await writer.abort();
    const reader = new ReadableStream({ start(c) { c.enqueue(); } }).getReader();
    note('read', shown((await reader.read()).value));
    await new ReadableStream({ start(c) { c.error(); } }).getReader().read().catch((e) => note('rejected', shown(e)));
    const ts = new TransformStream({ start(c) { c.enqueue(); c.error(); } });
    await ts.writable.getWriter().closed.catch((e) => note('rejected', shown(e)));
  })();"
  "cancel undefined, cancel undefined, write undefined, abort undefined, closed undefined, read undefined, rejected undefined, rejected undefined"

/-- spec 020 FR1 (Streams, with Web IDL §3.2.24.1, as web-platform-tests asserts it in `readable-streams/global.html`): the promises and the readers of a stream are of its realm, whichever realm the method is of; an error that
is thrown is of the method's. -/
def what_a_stream_makes_is_of_its_realm (R : Ready) : Bool := notes R "
  const other = newRealm(), of = (x) => x instanceof other.Object ? 'there' : 'here';
  const R = ReadableStream.prototype, stream = () => new other.ReadableStream();
  note(of(R.cancel.call(stream())), of(R.getReader.call(stream())), of(R.tee.call(stream())[0]), of(R.pipeTo.call(stream(), new WritableStream())));
  note(of(WritableStream.prototype.abort.call(new other.WritableStream())), of(WritableStreamDefaultWriter.prototype.write.call(new other.WritableStream().getWriter(), 1)));
  const reader = stream().getReader();
  note(of(ReadableStreamDefaultReader.prototype.read.call(reader)), of(reader.closed));
  const locked = stream(); locked.getReader();
  try { R.getReader.call(locked); } catch (e) { note(e.name, of(e)); }"
  "there there there there, there there, there there, TypeError here"

/-- spec 020 FR1 (Fetch §2.2.4, clone a body, §5.2, extract a body, step 10, §5.5): a stream can be the body of a response, which reads it to its end once, and a clone of the response has the other branch of a tee, with its own copy of
each chunk. A stream that is locked already is no body. -/
def a_body_that_is_a_stream (R : Ready) : Bool := notes R "
  (async () => {
    const chunk = new Uint8Array([104, 105]), bytes = () => new ReadableStream({ start(c) { c.enqueue(chunk); c.enqueue(new Uint8Array([33])); c.close(); } });
    const response = new Response(bytes()); note(response.bodyUsed, response.body.locked, response.headers.get('content-type'));
    const clone = response.clone(), reader = clone.body.getReader(), first = (await reader.read()).value;
    note(first, first === chunk, clone.bodyUsed, response.bodyUsed); chunk[0] = 72;
    const own = (await response.body.getReader().read()).value; note(own === chunk, first[0]);
    const other = new Response(bytes()); note((await other.body.getReader().read()).value);
    const locked = bytes(); locked.getReader(); try { new Response(locked); } catch (e) { note(e.name); }
  })().catch((e) => note('rejected', e));"
  "false false , 104,105 false true false, true 104, 72,105, TypeError"

/-- spec 020 FR5 (HTML §8.1.4.7, §8.1.6.4): a promise that is rejected and that nobody handles waits in a task to be told to its global object, and one that is handled before the microtasks are over doesn't. -/
def rejections_wait_to_be_told (R : Ready) : Bool :=
  let tasks (source : String) : Except String (List Name) := do
    let r ← (Live.new R "Window").mapError (·.why)
    let (_, _, r) ← (r.run R source).mapError (·.why)
    return r.state.page.tasks.map (·.source)
  tasks "new ReadableStream({ start(c) { c.error('E'); } }).getReader().read();" matches .ok [n%"DOM manipulation task source"] &&
    tasks "const p = Promise.reject(1); Promise.resolve().then(() => p.catch(() => {}));" matches .ok []

/-- spec 020 FR1, spec 002 FR7 (Fetch §5.3, §5.4; docs/spec-issues/fetch-slips.md): a request that is made of another one takes its body through a proxy, and the first one's is used then, unless it is given a body of its own;
`textStream()` gives the text of a body in UTF-8. Chromium, Firefox and WebKit note the same of requests, but Firefox takes no stream for a body; `textStream()` is in Chromium alone. -/
def bodies_go_through_others (R : Ready) : Bool := notesInTheEnd R "(async () => {
  const first = new Request('http://a/', { method: 'POST', body: 'abc' }), second = new Request(first, { headers: { a: 'b' } }); note(first.bodyUsed, second.bodyUsed, await second.text(), second.bodyUsed, second.headers.get('content-type') === null);
  const stream = new ReadableStream({ start(c) { c.enqueue(new TextEncoder().encode('é')); c.close(); } }), third = new Request('http://a/', { method: 'POST', body: stream, duplex: 'half' }), fourth = new Request(third);
  note(third.bodyUsed, await fourth.text()); try { new Request(first); note('fine'); } catch (e) { note(e.name); }
  const fifth = new Request('http://a/', { method: 'POST', body: 'x' }); new Request(fifth, { body: 'y' }); note(fifth.bodyUsed);
  const read = async (r) => { const reader = r.textStream().getReader(), all = []; for (;;) { const { done, value } = await reader.read(); if (done) return all.join('|'); all.push(value); } };
  note(await read(new Response('aé')), await read(new Response(new Uint8Array([0xEF, 0xBB, 0xBF, 97, 255]))) === 'a\\uFFFD', '[' + await read(new Response()) + ']');
  const r = new Response('a'); await r.text(); try { r.textStream(); } catch (e) { note(e.name); } })();"
  "true false abc true true, true é, TypeError, false, aé true [], TypeError"

/-- What has to be so of programs with streams, each by its name (`InterfacesTest.all`). -/
def all : List (String × (Ready → Bool)) :=
  [("a_stream_is_read_to_its_end", a_stream_is_read_to_its_end), ("pipes_and_transforms", pipes_and_transforms), ("a_pipe_is_aborted", a_pipe_is_aborted), ("a_stream_is_iterated", a_stream_is_iterated),
    ("byte_streams_are_filled_and_read", byte_streams_are_filled_and_read), ("a_stream_is_teed", a_stream_is_teed), ("a_writer_writes", a_writer_writes),
    ("steps_of_microtasks_have_a_realm", steps_of_microtasks_have_a_realm), ("a_handler_gives_a_promise", a_handler_gives_a_promise), ("a_body_has_its_bytes", a_body_has_its_bytes), ("what_nobody_gives_is_undefined", what_nobody_gives_is_undefined),
    ("what_a_stream_makes_is_of_its_realm", what_a_stream_makes_is_of_its_realm), ("rejections_wait_to_be_told", rejections_wait_to_be_told), ("a_body_that_is_a_stream", a_body_that_is_a_stream),
    ("bodies_go_through_others", bodies_go_through_others)]

end Run.StreamsTest
