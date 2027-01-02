// A page that asks a server of HTTP/3 for what a script says, for `mod.rs` beside this file: `GET <path>`, `POST <path> <content>`, with ` | <name>: <value>` behind it for each field, and `abort <n>` for the n-th of
// these. What came of each is one line: `200 <content>`, with the fields behind it whose names begin with `x-`, but for one that Firefox adds, `200 fail` when it broke off, `200 waits` without an end, and `none` without an answer.
async function answer(question) {
  const ask = async (path, body) => (await fetch(`http://127.0.0.1:${question.control}${path}`, { method: "POST", body })).json();
  const seen = [];
  const all = [];
  const begin = (step) => {
    const n = seen.length;
    const abort = new AbortController();
    const [first, ...fields] = step.split(" | ");
    const [, method, path, content] = /^(\S+) (\S+)(?: (.*))?$/s.exec(first);
    seen.push("none");
    all.push(abort);
    (async () => {
      let head = "";
      try {
        const answer = await fetch(`${question.origin}${path}`, { method, body: content, signal: abort.signal, cache: "no-store", headers: fields.map((own) => own.split(": ")) });
        head = `${answer.status} `;
        seen[n] = `${head}waits`;
        const text = await answer.text();
        const own = [...answer.headers].filter(([name]) => name.startsWith("x-") && name !== "x-firefox-http3").map(([name, value]) => ` | ${name}: ${value}`);
        seen[n] = head + text + own.join("");
      } catch {
        if (head) seen[n] = `${head}fail`;
      }
    })();
  };
  for (;;) {
    const { page } = await ask("/next", "");
    if (page === undefined) break;
    if (page.startsWith("abort ")) all[Number(page.slice(6)) - 1].abort();
    else begin(page);
    await new Promise((done) => setTimeout(done, 30));
  }
  return ask("/end", JSON.stringify(seen));
}
