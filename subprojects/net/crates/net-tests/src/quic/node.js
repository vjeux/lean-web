// The bridge to `ends.c` in the program of Node (spec 069 FR21): a line `{"call": <name>, "with": […]}` calls one of its functions, or one of those here. Bytes are `0x…`, and what only
// this process can hold is `{"known": <number>}`. `LIBRARY` stands in front, the path of what the C compiler made, and so does `certificates.js`.
const { isExternal } = require("util").types;
const library = { exports: {} };
process.dlopen(library, LIBRARY);

const known = new Map();
let handles = 0;
const inside = (own) =>
  Array.isArray(own) ? own.map(inside)
    : typeof own === "string" && own.startsWith("0x") ? Buffer.from(own.slice(2), "hex")
      : own?.known ? known.get(own.known) : own;
const outside = (own) => {
  if (Buffer.isBuffer(own)) return `0x${own.toString("hex")}`;
  if (Array.isArray(own)) return own.map(outside);
  if (!isExternal(own)) return own ?? null;
  known.set(++handles, own);
  return { known: handles };
};

const HERE = {
  versions: () => ({ node: process.versions.node, openssl: process.versions.openssl }),
  // One turn of an end: it does what it has to do now, what has come on its streams is read, and its datagrams are taken. What a step has changed goes out with the next one. The answer has whether it
  // is connected, the new streams of the other end, what each stream has given, these new ones at the end, the datagrams, and when it wants to be asked again.
  turn(end, streams) {
    const { step, accept, read, states, get, deadline } = library.exports;
    const isConnected = step(end) === 1;
    const accepted = [];
    const all = (next) => {
      const found = [];
      for (let some; (some = next()).length; ) found.push(some);
      return found;
    };
    for (let one; isConnected && (one = accept(end)); ) accepted.push(one);
    const given = isConnected ? [...streams, ...accepted.map(([stream]) => stream)].map((stream) => [Buffer.concat(all(() => read(stream))), states(stream)]) : [];
    const out = [];
    for (let some; (some = get(end)).length; step(end)) out.push(...some);
    return [isConnected, accepted, given, out, deadline(end)];
  },
  // A certificate and its key for `make`, and what a program that knows no DER is told of them.
  certificate(kind) {
    const own = key(kind, "server");
    return [Buffer.from(own.cert), Buffer.from(own.key), own.said];
  },
};

require("readline").createInterface({ input: process.stdin }).on("line", (line) => {
  let answer;
  try {
    const { call, with: given } = JSON.parse(line);
    answer = { is: outside((HERE[call] ?? library.exports[call])(...inside(given ?? []))) };
    if (call === "free" || call === "drop") known.delete(given[0].known);
  } catch (error) {
    answer = { failed: String(error.message) };
  }
  process.stdout.write(`${JSON.stringify(answer)}\n`);
});
