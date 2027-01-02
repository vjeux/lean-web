// `node -e <this> <certificate> <key>`: every host that there is, as a proxy shows it to a browser, over `http` and over `https`. It prints its port, and then takes a script in each line, `{"steps": […]}`, and answers it with
// `{"first": …}`, the address where a browser begins it. The browser comes back to `<back>/back#<what was seen>`, where `back` stands behind the first address.
const [certificate, key] = process.argv.slice(1);
const { readFileSync } = require("node:fs");
const { createServer } = require("node:http");
const { createInterface } = require("node:readline");
const tls = require("node:tls");

let [steps, seen, back] = [[], [], ""];

// The bytes of a head, in which `\xff` is one byte, and of what stands behind it.
const bytes = (head, body) =>
  Buffer.concat([...head.split(/(\\x[0-9a-f]{2})/).map((own) => (own.startsWith("\\x") ? Buffer.from([parseInt(own.slice(2), 16)]) : Buffer.from(own))), Buffer.from(body)]);

// Bytes as a text, or with `\xff` for each that is not of ASCII where they are none.
function shown(own) {
  const text = own.toString();
  return Buffer.from(text).equals(own) ? text : own.toString("latin1").replace(/[\x80-\xff]/g, (one) => `\\x${one.charCodeAt(0).toString(16)}`);
}

const BEGIN = "http://begin.example";

// A step, by what stands in it: `wait 1100`, or `[<who asks>[(<a page in it>)] ->|=>|=>> ]<address>[ <[<status>] <Set-Cookie> | …| ? | ! <cookie>]`.
function read(step) {
  if (step.startsWith("wait ")) return { kind: "wait", time: Number(step.slice(5)) };
  const [, by, inner, how, address, , sign, status = "200", rest = ""] = /^(?:([^\s(]+)(?:\((\S+)\))? (->|=>|=>>) )?(\S+)( ([<?!])(\d+)?(?: (.*))?)?$/s.exec(step);
  const kind = { "?": "read", "!": "write" }[sign] ?? { "=>": "go", "=>>": "post" }[how] ?? "fetch";
  return { kind, address: new URL(address).href, by: by ?? new URL(address).origin, inner, status, rest, sets: sign === "<" ? rest.split(" | ") : [] };
}

// Where a step begins: at its own address when it is about the document there, and else at a page of whoever asks.
function place(n) {
  if (n === steps.length) return `${back}/back#${encodeURIComponent(JSON.stringify(seen))}`;
  const { kind, address, by } = steps[n];
  if (kind === "wait") return `${BEGIN}/-/${n}`;
  return kind === "read" || kind === "write" ? address : `${new URL(by).origin}/-/${n}`;
}

// What a page does, as its script.
async function act({ n, kind, address, rest, time, inner }) {
  onmessage = ({ data }) => location.replace(data);
  if (inner) return void (document.body.appendChild(document.createElement("iframe")).src = `${inner}/-/in/${n}`);
  const next = async (said) => {
    const to = await (await fetch(`/-/next/${n}`, { method: "POST", body: said ?? "" })).text();
    if (parent === self) location.replace(to);
    else parent.postMessage(to, "*");
  };
  if (kind === "wait") return setTimeout(next, time);
  if (kind === "read") return next(document.cookie);
  if (kind === "write") return next(void (document.cookie = rest));
  if (kind === "go") return void (location.href = address);
  if (kind === "post") {
    const form = document.body.appendChild(Object.assign(document.createElement("form"), { method: "POST", action: address }));
    return form.submit();
  }
  await fetch(address, { credentials: "include", mode: "no-cors", cache: "no-store" }).catch(() => {});
  return next();
}

let now = 0;
const go = (address) => `<!doctype html><script>location.replace(${JSON.stringify(address)})</script>`;
const page = (n, step) => `<!doctype html><meta charset="utf-8"><body><script>(${act})(${JSON.stringify({ ...step, n }).replaceAll("<", "\\u003c")})</script>`;

function respond(scheme) {
  return (request, response) => {
    const address = new URL(request.url.startsWith("/") ? `${scheme}://${request.headers.host}${request.url}` : request.url);
    const said = [];
    request.on("data", (own) => said.push(own)).on("end", () => {
      const end = (body, sets = [], type = "text/html; charset=utf-8", status = 200) => {
        // Node would send no Set-Cookie with a control character, so its bytes go out without Node's help.
        const head = [`HTTP/1.1 ${status} `, `Content-Type: ${type}`, "Cache-Control: no-store", "Connection: close", ...sets.map((own) => `Set-Cookie: ${own}`)];
        response.socket.end(bytes(`${head.join("\r\n")}\r\n\r\n`, body));
      };
      const [, what, number] = /^\/-\/(next\/|in\/)?(\d+)$/.exec(address.pathname) ?? [];
      if (what === "next/") {
        const n = Number(number);
        if (steps[n].kind === "read") seen.push(Buffer.concat(said).toString());
        now = n + 1;
        return end(place(now), [], "text/plain");
      }
      if (address.pathname === "/-/begin") {
        back = decodeURIComponent(address.search.slice(1));
        return end(go(place(0)));
      }
      // The page in another one does what there is to do.
      if (number) return end(page(Number(number), { ...steps[Number(number)], ...(what && { inner: undefined }) }));
      const step = steps[now];
      if (!step || step.address !== address.href) return end("");
      if (step.kind === "read" || step.kind === "write") return end(page(now, step));
      const all = request.rawHeaders.filter((_, i, all) => i % 2 && all[i - 1].toLowerCase() === "cookie");
      if (!step.sets.length) seen.push(all.length ? shown(Buffer.from(all.join(" || "), "latin1")) : null);
      if (step.kind === "fetch") return end("", step.sets, "text/plain", step.status);
      now += 1;
      return end(go(place(now)), step.sets);
    });
  };
}

const inside = createServer(respond("https"));
const secure = tls.createServer({ cert: readFileSync(certificate), key: readFileSync(key) }, (socket) => inside.emit("connection", socket));
secure.on("tlsClientError", () => {});
const front = createServer(respond("http"));
front.on("connect", (_, socket, head) => {
  socket.on("error", () => {});
  socket.write("HTTP/1.1 200 \r\n\r\n");
  if (head.length) socket.unshift(head);
  secure.emit("connection", socket);
});
for (const own of [inside, front]) own.on("clientError", (_, socket) => socket.destroy());
front.listen(0, "127.0.0.1", () => console.log(front.address().port));
createInterface({ input: process.stdin })
  .on("line", (line) => {
    [steps, seen, back, now] = [JSON.parse(line).steps.map(read), [], "", 0];
    console.log(JSON.stringify({ first: `${BEGIN}/-/begin` }));
  })
  .on("close", () => process.exit());
