// A server of HTTP/3 that does what a script says: the QUIC below it is OpenSSL's, by `../quic/ends.c`, and every byte on its streams is the script's. `LIBRARY`, `CERTIFICATE`, `KEY` and `COUNT` stand in front.
// It prints `{"control": <port>, "ports": […], "key": <hash>}`, and then takes the steps of a script in each line, for the next of its ports. The page gets what it has to do from `http://127.0.0.1:<control>/next`, and
// the whole answer from `/end`: what it saw, and for each connection what came on its streams and how it ended. `mod.rs` beside this file makes and reads all bytes.
const { createHash, X509Certificate } = require("node:crypto");
const dgram = require("node:dgram");
const { readFileSync } = require("node:fs");
const http = require("node:http");
const { createInterface } = require("node:readline");

const library = { exports: {} };
process.dlopen(library, LIBRARY);
const quic = library.exports;
const [certificate, key] = [readFileSync(CERTIFICATE), readFileSync(KEY)];

const PAUSE = 30;
const began = process.hrtime.bigint();
const now = () => Number((process.hrtime.bigint() - began) / 1000n) + 1000000;
const sleep = (time) => new Promise((done) => setTimeout(done, time));
quic.start(Number(process.hrtime.bigint() % 1000000007n), now());

class Connection {
  constructor(end) {
    Object.assign(this, { end, streams: new Map(), named: new Map() });
  }

  turn() {
    this.isOpen = quic.step(this.end) === 1;
    for (let one; this.isOpen && (one = quic.accept(this.end)); ) this.streams.set(one[1], { own: one[0], id: one[1], came: Buffer.alloc(0) });
    for (const stream of this.streams.values()) {
      if (!stream.isMine || stream.id % 4 === 1) for (let some; (some = quic.read(stream.own)).length; ) stream.came = Buffer.concat([stream.came, some]);
      stream.states = quic.states(stream.own);
      if (stream.left?.length || stream.isEnding) this.write(stream, Buffer.alloc(0));
    }
    this.closed ??= quic.closed(this.end);
  }

  // What OpenSSL has no room for waits for the next turn.
  write(stream, bytes, isEnd = stream.isEnding) {
    stream.left = Buffer.concat([stream.left ?? Buffer.alloc(0), bytes]);
    stream.isEnding = isEnd;
    stream.left = stream.left.subarray(quic.write(stream.own, stream.left, isEnd ? 1 : 0));
    if (!stream.left.length) stream.isEnding = false;
  }

  open(name) {
    const one = quic.open(this.end, name.startsWith("bidi") ? 0 : 1);
    if (!one) return undefined;
    const stream = { own: one[0], id: one[1], came: Buffer.alloc(0), isMine: true };
    this.streams.set(stream.id, stream);
    this.named.set(name, stream);
    return stream;
  }
}

class Server {
  constructor(socket, steps) {
    Object.assign(this, { socket, steps, connections: [] });
    this.end = quic.make(1, Buffer.from("\x02h3"), "", "", certificate, key, 0, undefined);
    socket.on("message", (data, from) => {
      this.peer = from;
      quic.time(now());
      quic.put(this.end, data, from.port);
      this.turn();
    });
  }

  turn() {
    quic.time(now());
    quic.step(this.end);
    if (!this.connections.length && quic.said(this.end)) this.connections.push(new Connection(this.end));
    for (let more; this.connections.length && (more = quic.more(this.end)); ) this.connections.push(new Connection(more));
    for (const one of this.connections) one.turn();
    quic.step(this.end);
    for (let some; (some = quic.get(this.end)).length; quic.step(this.end)) for (const one of some) this.socket.send(one, this.peer.port, this.peer.address);
    clearTimeout(this.timer);
    const at = quic.deadline(this.end);
    if (at >= 0 && !this.isOver) this.timer = setTimeout(() => this.turn(), Math.max(0, (at - now()) / 1000));
  }

  // What is there within three seconds, for a browser that takes its time.
  async until(is) {
    for (let i = 0; i < 150; i++) {
      const found = is();
      if (found) return found;
      await sleep(20);
    }
  }

  async act({ connection, name, bytes, isEnd, reset, stop, close }) {
    const own = await this.until(() => (this.connections[connection]?.isOpen ? this.connections[connection] : undefined));
    if (!own) return;
    if (close !== undefined) quic.close(own.end, close, "");
    else {
      const stream = /^\d/.test(name) ? await this.until(() => own.streams.get(Number(name))) : (own.named.get(name) ?? own.open(name));
      if (!stream) return;
      if (bytes || isEnd) own.write(stream, Buffer.from(bytes, "hex"), isEnd);
      if (reset !== undefined) stream.isGivenUp = quic.reset(stream.own, reset) === 1;
      if (stop !== undefined) quic.stop(own.end, stream.id, stop);
    }
    this.turn();
  }

  // A stream as the client left it: its number, what came on it, whether it ended, and the codes with which the client gave it up or wanted no more of it. To the latter OpenSSL has given it up by itself, with the same code
  // (RFC 9000, 3.5).
  seen() {
    return this.connections.map(({ streams, closed }) => ({
      streams: [...streams.values()]
        .sort((a, b) => a.id - b.id)
        .map(({ id, came, isGivenUp, states: [reading, reset, writing, stop] = [] }) => ({ id, came: came.toString("hex"), isEnd: reading === 3, reset: reading === 5 ? reset : null, stop: writing === 5 || (writing === 4 && !isGivenUp) ? stop : null })),
      closed: closed && !closed[2] ? { code: closed[0], isQuics: Boolean(closed[3]) } : null,
    }));
  }

  stop() {
    this.isOver = true;
    clearTimeout(this.timer);
    this.socket.close();
  }
}

let server, doing;
const control = http.createServer((request, response) => {
  const said = [];
  request.on("data", (own) => said.push(own)).on("end", async () => {
    response.setHeader("Access-Control-Allow-Origin", "*");
    response.setHeader("Content-Type", "application/json");
    if (request.url !== "/end") return response.end(JSON.stringify((await next()) ?? {}));
    const answer = { page: JSON.parse(Buffer.concat(said).toString()), connections: server.seen() };
    server.stop();
    response.end(JSON.stringify(answer));
  });
});

// The next thing that the page does, and nothing behind the last one; what stands before it is done first.
async function next() {
  while (doing < server.steps.length) {
    const step = server.steps[doing++];
    if (step.page !== undefined) return step;
    if (step.wait !== undefined) await sleep(step.wait);
    else await server.act(step);
    await sleep(PAUSE);
  }
  await sleep(4 * PAUSE);
}

(async () => {
  const sockets = [];
  for (let i = 0; i < COUNT; i++) {
    const socket = dgram.createSocket("udp4");
    await new Promise((done) => socket.bind(0, "127.0.0.1", done));
    sockets.push(socket);
  }
  await new Promise((done) => control.listen(0, "127.0.0.1", done));
  const hash = createHash("sha256").update(new X509Certificate(certificate).publicKey.export({ type: "spki", format: "der" })).digest("base64");
  console.log(JSON.stringify({ control: control.address().port, ports: sockets.map((own) => own.address().port), key: hash }));
  createInterface({ input: process.stdin })
    .on("line", (line) => {
      server = new Server(sockets.shift(), JSON.parse(line));
      doing = 0;
      console.log("{}");
    })
    .on("close", () => process.exit());
})();
