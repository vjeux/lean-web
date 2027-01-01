// What a page gets out of compressed data (spec 062 FR16): the output, or that it fails; and what it gets when it compresses (FR17).

const bytes = (digits) =>
  Uint8Array.from({ length: digits.length / 2 }, (_, i) => Number.parseInt(digits.slice(2 * i, 2 * i + 2), 16));

const CRCS = Uint32Array.from({ length: 256 }, (_, n) => {
  for (let i = 0; i < 8; i++) n = n & 1 ? (n >>> 1) ^ 0xedb88320 : n >>> 1;
  return n;
});

const FAILED = { ended: "error", size: 0, crc32: 0 };

// All that a body gives. What it gives before it fails depends on the pieces in which it comes, so that is not said.
async function read(stream) {
  const reader = stream.getReader();
  let [size, crc] = [0, ~0];
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) return { ended: "done", size, crc32: ~crc >>> 0 };
      size += value.length;
      for (const byte of value) crc = CRCS[(crc ^ byte) & 255] ^ (crc >>> 8);
    }
  } catch {
    return FAILED;
  }
}

async function get(path) {
  // A response may fail before anybody reads its body.
  const response = await fetch(path).catch(() => null);
  return response && response.body ? read(response.body) : FAILED;
}

// The browser keeps a dictionary some time after it has read it, and offers it from then on: `/offered` says whether it did.
async function keep(number) {
  await get(`/dictionary/${number}`);
  for (let i = 0; i < 100; i++) {
    if (await (await fetch(`/offered/${number}/${i}`)).json()) return true;
    await new Promise((resolve) => setTimeout(resolve, 5 * (i + 1)));
  }
  return false;
}

// What a `CompressionStream` or a `DecompressionStream` gives for some chunks: all of it, and the sizes of the pieces that come out for each chunk, and at the end; and what it says when it fails.
async function through({ readable, writable }, chunks) {
  const [writer, reader] = [writable.getWriter(), readable.getReader()];
  const pieces = [[]];
  let [size, crc] = [0, ~0];
  let message;
  const failed = (error) => {
    message ??= `${error}`;
    return true;
  };
  // What came out before a stream fails is lost when nobody has asked for it by then.
  const all = (async () => {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) return false;
      pieces.at(-1).push(value.length);
      size += value.length;
      for (const byte of value) crc = CRCS[(crc ^ byte) & 255] ^ (crc >>> 8);
    }
  })().catch(failed);
  for (const chunk of chunks) {
    if (await writer.write(bytes(chunk)).catch(failed)) break;
    // By the next task everything has been read that came out.
    await new Promise((resolve) => {
      const { port1, port2 } = new MessageChannel();
      port1.onmessage = resolve;
      port2.postMessage(0);
    });
    pieces.push([]);
  }
  if (message === undefined) await writer.close().catch(failed);
  const isWhole = !(await all);
  return { ended: isWhole ? "done" : "error", size, crc32: ~crc >>> 0, pieces, message };
}

// What a page's name of a format, and a chunk of each kind, are told (spec 062 FR17): the error that is thrown, or `null`.
const KINDS = {
  buffer: (size, view) => (view ? new Uint8Array(size) : new ArrayBuffer(size)),
  shared: (_, view) => (view ? new Uint8Array(new SharedArrayBuffer(3)) : new SharedArrayBuffer(3)),
  resizable: (_, view) => (view ? new Uint8Array(new ArrayBuffer(3, { maxByteLength: 8 })) : new ArrayBuffer(3, { maxByteLength: 8 })),
  other: () => "abc",
  hasBuffer: () => ({ buffer: new ArrayBuffer(3) }),
};

async function given({ side, name, chunk }) {
  const Stream = side === "compress" ? CompressionStream : DecompressionStream;
  if (name !== undefined) {
    try {
      new Stream(name);
      return { thrown: null };
    } catch (error) {
      return { thrown: `${error}` };
    }
  }
  // The bindings are the same for both streams, and a buffer is always something to compress: what is thrown is theirs.
  const { readable, writable } = new CompressionStream("deflate");
  const writer = writable.getWriter();
  readable.getReader().read().catch(() => {});
  writer.closed.catch(() => {});
  return { thrown: await writer.write(KINDS[chunk.kind](chunk.size, chunk.view)).then(() => null, (error) => `${error}`) };
}

let kept = 0;

async function answer({ format, path, dictionary, to, chunks, given: asked }) {
  if (asked) return given(asked);
  if (chunks) return through(to ? new CompressionStream(to) : new DecompressionStream(format), chunks);
  if (dictionary && dictionary !== kept) {
    if (!(await keep(dictionary))) throw new Error("the browser offers no dictionary");
    kept = dictionary;
  }
  return get(path);
}
