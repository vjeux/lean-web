// TLS as Node has it, which is OpenSSL's: a line of JSON for each line of JSON (spec 069 FR21).
//
// A server is one end of a connection in memory, and whoever asks carries the bytes to its client and back. `both` gives the same server Node's own client, so
// that somebody else says what these two sides come to.
"use strict";
const crypto = require("crypto");
const tls = require("tls");
const { Duplex } = require("stream");
const OPTIONS = crypto.constants;

const der = (tag, ...parts) => {
  const body = Buffer.concat(parts.map((part) => Buffer.from(part)));
  const size = body.length < 128 ? [body.length]
    : body.length < 256 ? [0x81, body.length] : [0x82, body.length >> 8, body.length & 255];
  return Buffer.concat([Buffer.from([tag, ...size]), body]);
};
const NAME = (name) => der(0x30, der(0x31, der(0x30, [0x06, 0x03, 0x55, 0x04, 0x03], der(0x0c, Buffer.from(name)))));
const ECDSA_SHA256 = Buffer.from("300a06082a8648ce3d040302", "hex");
const IS_AN_AUTHORITY = Buffer.from("a3133011300f0603551d130101ff040530030101ff", "hex");
const TIMES = der(0x30, der(0x17, Buffer.from("200101000000Z")), der(0x17, Buffer.from("491231235959Z")));
const pem = (bytes) => `-----BEGIN CERTIFICATE-----\n${bytes.toString("base64").replace(/.{64}/g, "$&\n")}\n-----END CERTIFICATE-----\n`;

// The certificates here are of one authority. Nobody but the server that wants one of its client looks at who has signed them.
const authority = crypto.generateKeyPairSync("ec", { namedCurve: "P-256" });
let count = 1;
function certificate(publicKey, name, isAuthority) {
  const what = der(0x30, [0xa0, 3, 2, 1, 2], [2, 1, count++ & 127], ECDSA_SHA256, NAME("an authority"), TIMES, NAME(name),
    publicKey.export({ type: "spki", format: "der" }), isAuthority ? IS_AN_AUTHORITY : []);
  return der(0x30, what, ECDSA_SHA256, der(3, [0], crypto.sign("sha256", what, authority.privateKey)));
}
const ANCHOR = certificate(authority.publicKey, "an authority", true);

const KINDS = {
  p256: ["ec", { namedCurve: "P-256" }],
  p384: ["ec", { namedCurve: "P-384" }],
  p521: ["ec", { namedCurve: "P-521" }],
  ed25519: ["ed25519", {}],
  rsa: ["rsa", { modulusLength: 2048 }],
  "rsa-pss": ["rsa-pss", { modulusLength: 2048 }],
  "ml-dsa-44": ["ml-dsa-44", {}],
  "ml-dsa-65": ["ml-dsa-65", {}],
  "ml-dsa-87": ["ml-dsa-87", {}],
};

// What a key is, for a program that knows no DER: `key` has the point, the bytes, or the modulus.
function said(kind, { publicKey, privateKey }) {
  const hex = (text) => Buffer.from(text, "base64url").toString("hex");
  if (kind === "rsa-pss") {
    const spki = publicKey.export({ type: "spki", format: "der" });
    const at = spki.indexOf(Buffer.from([2, 0x82, 1, 1, 0]));
    return { kind, key: spki.toString("hex", at + 5, at + 261), exponent: "010001" };
  }
  const own = privateKey.export({ format: "jwk" });
  if (kind.startsWith("ml-dsa")) return { kind, key: hex(own.pub) };
  if (kind === "rsa") return { kind, key: hex(own.n), exponent: hex(own.e), secret: hex(own.d) };
  return { kind, key: own.y ? `04${hex(own.x)}${hex(own.y)}` : hex(own.x), secret: hex(own.d) };
}

const keys = new Map();
function key(kind, whose) {
  const name = `${whose} ${kind}`;
  if (!keys.has(name)) {
    const pair = crypto.generateKeyPairSync(...KINDS[kind]);
    const own = certificate(pair.publicKey, "localhost", false);
    keys.set(name, {
      cert: pem(own), key: pair.privateKey.export({ type: "pkcs8", format: "pem" }),
      said: { ...said(kind, pair), certificate: own.toString("hex") },
    });
  }
  return keys.get(name);
}

// One end of a transport: what is written into it goes to `out`. An end that has read all ends what it writes, as sockets do.
class End extends Duplex {
  constructor(out) {
    super({ allowHalfOpen: false });
    this.out = out;
  }
  _read() {}
  _write(chunk, _, done) {
    this.out(chunk);
    done();
  }
  _final(done) {
    this.out(null);
    done();
  }
}

let steps = 0;
// Until nothing happens any more: all of it is in this process, and most of it in one step.
async function settle() {
  for (let quiet = 0; quiet < 5; quiet++) {
    const before = steps;
    await new Promise(setImmediate);
    if (steps !== before) quiet = -1;
  }
}

const VERSIONS = { 769: "TLSv1", 770: "TLSv1.1", 771: "TLSv1.2", 772: "TLSv1.3" };
const versions = (own) => ({ minVersion: VERSIONS[Math.min(...own)], maxVersion: VERSIONS[Math.max(...own)] });

// How an end says what happens to it.
function follow(socket, events, exported) {
  const say = (event) => {
    steps++;
    events.push(event);
  };
  const complete = () => {
    const { label, context, size } = exported;
    const value = socket.exportKeyingMaterial(size, label, context === undefined ? undefined : Buffer.from(context, "hex"));
    say({
      is: "complete", version: Number(Object.keys(VERSIONS).find((own) => VERSIONS[own] === socket.getProtocol())), name: socket.getCipher().name,
      protocol: socket.alpnProtocol || null, isResumed: socket.isSessionReused(), exported: value.toString("hex"),
    });
  };
  socket.on("secure", complete);
  let hasFailed = false;
  const failed = (error) => {
    if (hasFailed) return;
    hasFailed = true;
    const alert = /SSL alert number (\d+)/.exec(error.message);
    say({ is: "failed", isOurs: !alert, alert: alert ? Number(alert[1]) : null, why: error.code ?? error.message });
  };
  socket.on("_tlsError", failed);
  socket.on("error", failed);
  socket.on("end", () => say({ is: "ended" }));
}

tls.CLIENT_RENEG_LIMIT = 1000;

// The parameters of a group whose prime has 1,024 bits, the second one of RFC 2409, as PEM.
function smallField() {
  const group = crypto.getDiffieHellman("modp2");
  const number = (bytes) => der(2, bytes[0] & 128 ? [0] : [], bytes);
  return pem(der(0x30, number(group.getPrime()), number(group.getGenerator()))).replaceAll("CERTIFICATE", "DH PARAMETERS");
}

let server;
// `certificate` is `none`, `asked` or `needed`: whether it wants one of the client. `hasSmallField` says that its group for Diffie-Hellman is the small one.
function serve(own) {
  const chosen = own.kinds.map((kind) => key(kind, "server"));
  const wants = own.certificate !== "none";
  const options = {
    key: chosen.map((one) => one.key), cert: chosen.map((one) => one.cert), ...versions(own.versions), ciphers: own.ciphers,
    ecdhCurve: own.groups, dhparam: own.hasSmallField ? smallField() : "auto", ALPNProtocols: own.protocols.length ? own.protocols : undefined,
    honorCipherOrder: own.prefers, sessionIdContext: "one", requestCert: wants, rejectUnauthorized: own.certificate === "needed",
    ca: wants ? [pem(ANCHOR)] : undefined, secureOptions: own.hasTickets ? 0 : OPTIONS.SSL_OP_NO_TICKET,
  };
  const listener = new tls.Server(options);
  const sessions = new Map();
  if (!own.hasTickets) {
    listener.on("newSession", (id, data, done) => {
      sessions.set(id.toString("hex"), data);
      done();
    });
    listener.on("resumeSession", (id, done) => done(null, sessions.get(id.toString("hex")) ?? null));
  }
  if (own.status) listener.on("OCSPRequest", (_, __, done) => done(null, Buffer.from(own.status, "hex")));
  server = { own, options, listener, context: tls.createSecureContext(options) };
  return chosen.map((one) => one.said);
}

function accept(out, exported) {
  const { own, options, listener, context } = server;
  const end = new End(out);
  const socket = new tls.TLSSocket(end, { ...options, isServer: true, server: listener, secureContext: context });
  if (own.fragment) socket.setMaxSendFragment(own.fragment);
  const events = [];
  follow(socket, events, exported);
  socket.on("data", () => steps++);
  return { end, socket, events };
}

// Bytes on their way to the other end. They come when whoever has written them is done with that, as with a network: Node's client does not see an alert that comes in the middle of
// its own flight.
function carry(chunk, to) {
  steps++;
  if (chunk) setImmediate(() => { steps++; to().push(chunk); });
}

// Node's own client at the same server, so many times, each with the session of the time before.
async function both(own, times) {
  const outcomes = [];
  let session;
  for (let i = 0; i < times; i++) {
    let client;
    const { end, socket: far, events: theirs } = accept((chunk) => carry(chunk, () => client), own.exports);
    client = new End((chunk) => carry(chunk, () => end));
    const identity = own.own ? key(own.own, "client") : {};
    const events = [];
    let near;
    try {
      near = tls.connect({
        socket: client, ...versions(own.versions), ciphers: own.ciphers, ecdhCurve: own.groupNames, sigalgs: own.schemeNames,
        servername: own.name, ALPNProtocols: own.protocols.length ? own.protocols : undefined, rejectUnauthorized: false, session,
        requestOCSP: own.takesStatus, cert: identity.cert, key: identity.key,
        secureOptions: own.takesTickets ? 0 : OPTIONS.SSL_OP_NO_TICKET,
      });
    } catch (error) {
      return { outcomes, why: error.code ?? error.message };
    }
    near.on("session", (data) => (session = data));
    near.on("data", () => steps++);
    near.on("OCSPResponse", (status) => events.push({ is: "status", status: status?.toString("hex") ?? null }));
    follow(near, events, own.exports);
    await settle();
    if (near.getProtocol() === "TLSv1.2" && events.some((event) => event.is === "complete")) session = near.getSession();
    outcomes.push({ ours: events, theirs });
    near.end();
    await settle();
    near.destroy();
    far.destroy();
    await settle();
  }
  return { outcomes, why: null };
}

let connection;
let out = [];
let data = [];
async function answer(request) {
  const bytes = () => Buffer.from(request.bytes, "hex");
  switch (request.ask) {
    case "versions":
      return process.versions;
    case "serve":
      try {
        return { keys: serve(request.server), own: request.own ? key(request.own, "client").said : null, why: null };
      } catch (error) {
        return { keys: [], own: null, why: error.code ?? error.message };
      }
    case "both":
      return both(request.client, request.connections);
    case "accept":
      connection?.socket.destroy();
      await settle();
      out = [];
      data = [];
      connection = accept((chunk) => {
        steps++;
        if (chunk) out.push(chunk);
      }, request.exports);
      connection.socket.on("data", (chunk) => data.push(chunk));
      break;
    case "receive":
      if (request.bytes) connection.end.push(bytes());
      break;
    case "send":
      connection.socket.write(bytes());
      break;
    case "renegotiate":
      connection.socket.renegotiate({}, () => {});
      break;
    case "close":
      connection.socket.end();
      break;
    default:
      throw new Error(`nothing to answer to ${request.ask}`);
  }
  await settle();
  const said = { out: Buffer.concat(out).toString("hex"), data: Buffer.concat(data).toString("hex"), events: connection.events.splice(0) };
  out = [];
  data = [];
  return said;
}

// One question after the other, however they come.
let last = Promise.resolve();
require("readline").createInterface({ input: process.stdin }).on("line", (line) => {
  last = last.then(async () => process.stdout.write(`${JSON.stringify(await answer(JSON.parse(line)))}\n`));
});
