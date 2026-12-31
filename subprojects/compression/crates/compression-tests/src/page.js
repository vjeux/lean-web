// What a page gets out of compressed data (spec 062 FR16): the output, or that it fails; and what it gets when it compresses (FR17).

const bytes = (digits) =>
  Uint8Array.from({ length: digits.length / 2 }, (_, i) => Number.parseInt(digits.slice(2 * i, 2 * i + 2), 16));

const CRCS = Uint32Array.from({ length: 256 }, (_, n) => {
  for (let i = 0; i < 8; i++) n = n & 1 ? (n >>> 1) ^ 0xedb88320 : n >>> 1;
  return n;
});

const FAILED = { ended: "error", size: 0, crc32: 0 };

// All that a stream gives. What it gives before it fails depends on the pieces in which its input comes, so that is not said.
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

// What a `CompressionStream` gives for some chunks: all of it, and the sizes of the pieces that come out for each chunk, and at the end.
async function compress(format, chunks) {
  const { readable, writable } = new CompressionStream(format);
  const [writer, reader] = [writable.getWriter(), readable.getReader()];
  const pieces = [[]];
  let [size, crc] = [0, ~0];
  const all = (async () => {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) return;
      pieces.at(-1).push(value.length);
      size += value.length;
      for (const byte of value) crc = CRCS[(crc ^ byte) & 255] ^ (crc >>> 8);
    }
  })();
  for (const chunk of chunks) {
    await writer.write(bytes(chunk));
    // By the next task everything has been read that came out.
    await new Promise((resolve) => {
      const { port1, port2 } = new MessageChannel();
      port1.onmessage = resolve;
      port2.postMessage(0);
    });
    pieces.push([]);
  }
  await writer.close();
  await all;
  return { ended: "done", size, crc32: ~crc >>> 0, pieces };
}

let kept = 0;

async function answer({ format, data, path, dictionary, to, chunks }) {
  if (to) return compress(to, chunks);
  if (dictionary && dictionary !== kept) {
    if (!(await keep(dictionary))) throw new Error("the browser offers no dictionary");
    kept = dictionary;
  }
  if (path) return get(path);
  const { readable, writable } = new DecompressionStream(format);
  const writer = writable.getWriter();
  const ignore = () => {};
  writer.write(bytes(data)).catch(ignore);
  writer.close().catch(ignore);
  return read(readable);
}
