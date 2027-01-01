// HTTP/1.1 as Node's own parser reads it, for its server and for its client: a line of JSON for each line of JSON (spec 069 FR21).
//
// What Node's JavaScript answers behind a head, whoever asks says in `answers`: 0 to go on, 1 for no content, 2 for no content and another protocol behind it. It answers 1 behind an interim
// response in any case, and 0 behind a request that has a content, which the parser would else read as the next request. Where another protocol begins, nothing more is asked: the parser tells of no fault behind that.

process.noDeprecation = true;
const http = require("http");
const { HTTPParser, methods } = require("_http_common");

// The names of the methods by their numbers, as the parser itself has them: a request with `RTSP` in its version has some that no program is told.
const names = new Map();
const others = ["ANNOUNCE", "DESCRIBE", "FLUSH", "GET_PARAMETER", "PAUSE", "PLAY", "RECORD", "REDIRECT", "SETUP", "SET_PARAMETER", "TEARDOWN"];
for (const name of [...methods, ...others]) {
  const own = new HTTPParser();
  own.initialize(HTTPParser.REQUEST, {});
  own[HTTPParser.kOnHeadersComplete | 0] = (...head) => { names.set(head[3], name); return 0; };
  own.execute(Buffer.from(`${name} / ${others.includes(name) ? "RTSP/1.0" : "HTTP/1.1"}\r\n\r\n`));
}

// `more` stands behind the pieces, for a parser that sees a fault only at the end of a line.
async function messages({ isServer, answers, pieces, isEnded, more }) {
  const events = [];
  const own = new HTTPParser();
  own.initialize(isServer ? HTTPParser.REQUEST : HTTPParser.RESPONSE, {});
  // As Node's server and client have it when nobody says something else: 1,000 fields.
  own.maxHeaderPairs = 2000;
  let fields = [], target = "", heads = 0, isLast = false, isOver = false;
  own[HTTPParser.kOnMessageBegin | 0] = () => {
    [fields, target] = [[], ""];
    events.push({ is: "begins" });
  };
  own[HTTPParser.kOnHeaders | 0] = (some, part) => {
    fields.push(...some.slice(0, own.maxHeaderPairs - fields.length));
    target += part;
  };
  own[HTTPParser.kOnHeadersComplete | 0] = (major, minor, all, method, url, status, reason, switches, persists) => {
    const head = { is: "head", version: `${major}.${minor}`, fields: pairs((all ?? fields).slice(0, own.maxHeaderPairs)), persists, switches };
    events.push(isServer ? { ...head, method: names.get(method), target: hex(url ?? target) } : { ...head, status, reason: hex(reason) });
    fields = [];
    const said = answers[heads % answers.length];
    const hasContent = head.fields.some(([name]) => /^(content-length|transfer-encoding)$/i.test(Buffer.from(name, "hex").toString("latin1")));
    const answer = isServer ? (said === 2 && !hasContent ? 2 : 0) : status >= 100 && status < 200 && status !== 101 ? 1 : said;
    heads++;
    isLast = switches || status === 101 || answer === 2;
    return answer;
  };
  own[HTTPParser.kOnBody | 0] = (bytes) => { events.push({ is: "content", bytes: bytes.toString("hex") }); };
  own[HTTPParser.kOnMessageComplete | 0] = () => {
    if (fields.length > 0) events.push({ is: "trailers", fields: pairs(fields) });
    fields = [];
    events.push({ is: "ends" });
    isOver = isLast;
  };
  const failed = (why) => { events.push({ is: "failed", why: why.code, at: why.bytesParsed }); };
  for (const piece of more ? [...pieces, more] : pieces) {
    const bytes = Buffer.from(piece, "hex");
    if (bytes.length === 0) continue;
    const read = own.execute(bytes);
    if (typeof read !== "number") {
      failed(read);
      return events;
    }
    if (isOver || read < bytes.length) {
      events.push({ is: "stops", left: bytes.length - read });
      return events;
    }
  }
  if (isEnded) {
    const over = own.finish();
    if (over) failed(over);
  }
  return events;
}

// The status codes that Node's own server answers with when nobody has told it what to do with a fault.
async function answers({ pieces }) {
  const server = http.createServer({ keepAliveTimeout: 0 }, (request, response) => {
    steps++;
    request.resume();
    response.end();
  });
  const end = new End();
  server.emit("connection", end);
  for (const piece of pieces) end.push(Buffer.from(piece, "hex"));
  await settle();
  end.destroy();
  return [...Buffer.concat(end.written).toString("latin1").matchAll(/^HTTP\/1\.1 (\d+)/gm)].map((own) => own[1]);
}

const ASKED = { versions: () => ({ node: process.versions.node, llhttp: process.versions.llhttp }), messages, answers };
