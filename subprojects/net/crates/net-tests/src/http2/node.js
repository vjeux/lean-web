// HTTP/2 as Node has it from nghttp2, its client and its server (spec 069 FR21).
//
// `begin` begins with a client, `request` sends a request with it, `goaway` says that the connection ends, and `receive` has bytes that whoever asks has made up for the server's. `serve` begins with a server that has
// its answers in the order of the requests, and `feed` gives it bytes of a client.
const http2 = require("http2");

// Node looks at ORIGIN frames over TLS only, and takes the first origin of its set from the socket. That is one which it has put around the connection here.
for (const [name, value] of [["encrypted", true], ["alpnProtocol", "h2"], ["servername", "a.test"]]) {
  Object.defineProperty(require("net").Socket.prototype, name, { get() { return this.stream?.isSecured ? value : undefined; } });
}

let end, session, streams, others;

function watch(id, stream, own) {
  streams[id] = own;
  // On a pushed stream Node calls an interim response `push`, too.
  const isInterim = (head) => head[":status"] >= 100 && head[":status"] < 200;
  const parts = (kind) => (head, flags, raw) => {
    steps++;
    own.parts.push([isInterim(head) ? "interim" : kind, pairs(raw)]);
    own.sensitive.push(...head[http2.sensitiveHeaders]);
  };
  stream.on("headers", parts("interim"));
  stream.on("response", parts("final"));
  stream.on("push", parts("final"));
  stream.on("trailers", parts("trailers"));
  stream.on("data", (part) => { steps++; own.content += part.toString("hex"); });
  stream.on("end", () => { steps++; own.isEnded = true; });
  stream.on("close", () => { steps++; own.code = stream.rstCode ?? null; });
  stream.on("error", () => { steps++; });
}

async function said() {
  await settle();
  // A session that is over has ended its side, and says its error when the server has ended the other one.
  if (session.destroyed && !end.destroyed && !end.readableEnded) {
    end.push(null);
    await settle();
  }
  const out = Buffer.concat(end.written).toString("hex");
  end.written = [];
  return { out, streams, others, isOver: session.destroyed };
}

async function begin({ settings }) {
  end?.destroy();
  end = new End();
  streams = {};
  others = [];
  const own = end;
  own.isSecured = true;
  session = http2.connect("http://a.test", { createConnection: () => own, settings });
  const [now, all, mine] = [session, streams, others];
  now.on("stream", (stream, head, flags, raw) => {
    steps++;
    const sensitive = [...head[http2.sensitiveHeaders]];
    if (mine === others) watch(stream.id, stream, { request: pairs(raw), sensitive, parts: [], content: "", isEnded: false, code: null });
  });
  now.on("goaway", (code, last, data) => { steps++; mine.push(["leaving", code, last, data?.toString("hex") ?? ""]); });
  now.on("ping", (data) => { steps++; mine.push(["ping", data.toString("hex")]); });
  now.on("remoteSettings", () => { steps++; mine.push(["settings"]); });
  now.on("localSettings", () => { steps++; mine.push(["acknowledged"]); });
  now.on("altsvc", (value, origin, stream) => { steps++; mine.push(["alternatives", stream, hex(origin), hex(value)]); });
  now.on("origin", (origins) => { steps++; mine.push(["origins", origins.map(hex)]); });
  now.on("error", (error) => { steps++; mine.push(["error", error.code, error.errno ?? null]); });
  now.on("frameError", (type, code, id) => { steps++; mine.push(["frameError", type, code, id]); });
  return said();
}

async function request({ fields, isEnd, content }) {
  let stream;
  try {
    stream = session.request(fields.flat(), { endStream: isEnd });
  } catch (error) {
    return { ...(await said()), refused: error.code };
  }
  if (!isEnd) {
    if (content) stream.write(Buffer.from(content, "hex"));
  }
  const own = { request: null, sensitive: [], parts: [], content: "", isEnded: false, code: null };
  // It has its number when it goes out.
  const place = `new ${Object.keys(streams).length}`;
  watch(place, stream, own);
  const answer = await said();
  if (stream.id !== undefined) {
    delete streams[place];
    streams[stream.id] = own;
  }
  return { ...answer, stream: stream.id ?? null };
}

async function receive({ pieces }) {
  for (const piece of pieces) {
    if (end.destroyed) break;
    end.push(Buffer.from(piece, "hex"));
    await new Promise(setImmediate);
  }
  return said();
}

async function goaway({ code, last, data }) {
  if (!session.destroyed) session.goaway(code, last, Buffer.from(data, "hex"));
  return said();
}

let server, answers, asked;
async function serve({ settings, answers: all }) {
  server?.end.destroy();
  answers = all;
  asked = [];
  const own = new End();
  const now = http2.performServerHandshake(own, { settings });
  server = { end: own, session: now };
  now.on("error", (error) => { steps++; asked.push({ error: error.code }); });
  now.on("stream", (stream, _, flags, raw) => {
    steps++;
    const request = { stream: stream.id, fields: pairs(raw), content: "", trailers: [], isEnded: Boolean(flags & 1) };
    asked.push(request);
    stream.on("data", (part) => { steps++; request.content += part.toString("hex"); });
    stream.on("trailers", (_, flags, raw) => { steps++; request.trailers = pairs(raw); });
    stream.on("end", () => { steps++; request.isEnded = true; });
    stream.on("error", () => { steps++; });
    const answer = answers.shift() ?? { status: 200, fields: [], size: 0 };
    // One that answers before the end of the request does not want the rest of it (RFC 9113, 8.1).
    const isWhole = Boolean(flags & 1);
    if (!isWhole && !answer.isEarly) return stream.on("end", () => respond(stream, answer));
    respond(stream, answer);
  });
  return feed({ bytes: "" });
}

function respond(stream, answer) {
  for (const status of answer.interim ?? []) stream.additionalHeaders({ ":status": status });
  if (answer.push && stream.pushAllowed) {
    stream.pushStream({ ":path": answer.push }, (error, pushed) => {
      if (error) return;
      pushed.on("error", () => { steps++; });
      pushed.respond({ ":status": 200 });
      pushed.end("pushed");
    });
  }
  const head = { ":status": answer.status };
  for (const [name, value] of answer.fields) head[name] = value;
  stream.respond(head, { waitForTrailers: Boolean(answer.trailer) });
  if (answer.trailer) stream.on("wantTrailers", () => { steps++; stream.sendTrailers({ "x-trailer": answer.trailer }); });
  stream.end(Buffer.alloc(answer.size, "abcdefghijklmnopqrstuvwxyz"));
}

async function feed({ bytes }) {
  if (bytes) server.end.push(Buffer.from(bytes, "hex"));
  await settle();
  const out = Buffer.concat(server.end.written).toString("hex");
  server.end.written = [];
  return { out, requests: asked, isOver: server.session.destroyed };
}

const ASKED = { versions: () => ({ node: process.versions.node, nghttp2: process.versions.nghttp2 }), begin, request, goaway, receive, serve, feed };
