// The tests of http-tests/cache-tests as they are: the suite's own client asks, its own server answers, and it judges by itself. What stands between the two, `fetch`, is whoever asks this: a line of JSON for
// each line of JSON (spec 069 FR6, FR21).
//
// `open` loads the suite from its `directory` and says which tests it has. `begin` begins with one of them, for a cache of a browser or for a shared one, and its answer is what the suite's client wants next, or how the
// test has ended. `serve` gives bytes to the suite's server, on a connection of their own, and `reply` and `fail` are what comes of a `fetch`. Each of these comes `at` a time in milliseconds.
//
// The clock is made up. It stands still but for the pauses of the suite, which are over at once, and for what it is told, and no number is random, so that a test has the same end every time.

const http = require("http");
const { registerHooks } = require("module");
const { pathToFileURL } = require("url");

// Of undici the suite uses one thing, in its tests of interim responses: an agent that hands each of them to a handler.
const UNDICI = "cache-tests:undici";
registerHooks({
  resolve: (name, context, next) => name === "undici" ? { url: UNDICI, format: "module", shortCircuit: true } : next(name, context),
  load: (url, context, next) => url === UNDICI
    ? { source: "export class Agent { compose(own) { return own; } }", format: "module", shortCircuit: true } : next(url, context),
});

let now = 0;
Date.now = () => now;
Math.random = () => 0;
const timers = new Map();
let last = 0;
globalThis.setTimeout = (call, delay, ...more) => { timers.set(++last, { at: now + delay, run: () => call(...more) }); return last; };
globalThis.clearTimeout = (id) => { timers.delete(id); };

// Go on to the next time at which something happens, if there is one.
function pass() {
  const next = [...timers].sort(([a, one], [b, other]) => one.at - other.at || a - b)[0];
  if (!next) return false;
  timers.delete(next[0]);
  now = Math.max(now, next[1].at);
  steps++;
  next[1].run();
  return true;
}

// The address of the suite's server. Nobody looks it up.
const SITE = "http://cache.test";
let tests, client, settings, server, handle;
async function open({ directory }) {
  const load = (file) => import(pathToFileURL(`${directory}/${file}`).href);
  [{ default: tests }, client, settings, server, { default: handle }] = await Promise.all([
    "tests/index.mjs", "test-engine/client/test.mjs", "test-engine/client/config.mjs", "test-engine/server/utils.mjs", "test-engine/server/handle-test.mjs",
  ].map(load));
  settings.setBaseUrl(SITE);
  // As `test-engine/client/runner.mjs` has it.
  const own = ({ id, kind, browser_only, browser_skip, cdn_only }) => ({ id, kind: kind ?? "required", isForBrowsers: !browser_skip && !cdn_only, isForOthers: !browser_only });
  return tests.flatMap((set) => set.tests.map((one) => ({ set: set.id, ...own(one) })));
}

// What the suite's client wants: one request at a time.
let wanted, isOver;
globalThis.fetch = (url, init = {}) => {
  steps++;
  const [, place, id] = new URL(url).pathname.split("/");
  const answer = (status, content) => Promise.resolve({ status, text: async () => content });
  // What it tells its server before the test, and what it asks it afterwards, goes by no cache.
  if (place === "config") {
    server.setConfig(id, JSON.parse(init.body));
    return answer(201, "OK");
  }
  if (place === "state") return server.stash.has(id) ? answer(200, JSON.stringify(server.stash.get(id))) : answer(404, "");
  return new Promise((done, failed) => {
    wanted = { url, init, done, failed };
    init.signal?.addEventListener("abort", () => failed(init.signal.reason));
  });
};

async function goOn(id) {
  for (;;) {
    await settle();
    if (wanted) {
      const { url, init } = wanted;
      // No value begins or ends with a space or a tab (Fetch, §2.2.2, “normalize”), though some of the suite do.
      const fields = init.headers.map(([name, value]) => [hex(name), hex(String(value).replace(/^[\t\n\r ]+|[\t\n\r ]+$/g, ""))]);
      return { is: "fetch", now, method: init.method ?? "GET", url, fields, content: init.body ?? null, mode: init.cache ?? "default" };
    }
    if (isOver) return { is: "over", result: client.testResults[id] };
    if (!pass()) throw new Error(`nothing happens any more in ${id}`);
  }
}

let current;
async function begin({ id, isBrowser, at }) {
  [now, current, wanted, isOver] = [at, id, undefined, false];
  timers.clear();
  server.configs.clear();
  server.stash.clear();
  delete client.testResults[id];
  settings.setUseBrowserCache(isBrowser);
  // The suite writes into its tests as it goes, so each run has a copy.
  const own = structuredClone(tests.flatMap((set) => set.tests).find((one) => one.id === id));
  client.makeTest(own).then(() => { steps++; isOver = true; });
  return goOn(id);
}

// The server of the suite behind Node's, whose date is that of this clock too.
const origin = http.createServer((request, response) => {
  steps++;
  response.sendDate = false;
  const end = response.end;
  response.end = function (...more) {
    if (!this.headersSent && !this.hasHeader("date")) this.setHeader("Date", new Date(now).toUTCString());
    return end.apply(this, more);
  };
  handle(new URL(request.url, SITE).pathname.split("/").slice(2), request, response);
});

// Behind its answer the connection is over: Node ends one on which nobody asks anything more.
async function serve({ bytes, at }) {
  now = at;
  const end = new End();
  origin.emit("connection", end);
  end.push(Buffer.from(bytes, "hex"));
  await settle();
  // It may take its time.
  while (end.written.length === 0 && !end.destroyed && pass()) await settle();
  end.destroy();
  return { now, out: Buffer.concat(end.written).toString("hex") };
}

// What a `fetch` gives. Names and values are of Latin-1, as Fetch has them (§2.2.2).
async function reply({ status, fields, content, interim, at }) {
  now = at;
  const text = (digits) => Buffer.from(digits, "hex").toString("latin1");
  const { done, init } = wanted;
  wanted = undefined;
  for (const [code, own] of interim) {
    const headers = Object.fromEntries(own.map(([name, value]) => [text(name).toLowerCase(), text(value)]));
    init.dispatcher?.((_, handler) => handler.onResponseStart({}, code, headers))({}, {});
  }
  const headers = new Headers(fields.map(([name, value]) => [text(name), text(value)]));
  done({ status, statusText: "", headers, text: async () => Buffer.from(content, "hex").toString() });
  return goOn(current);
}

async function fail({ at }) {
  now = at;
  const { failed } = wanted;
  wanted = undefined;
  failed(new TypeError("no response"));
  return goOn(current);
}

const ASKED = { open, begin, serve, reply, fail };
