// A connection of WebSocket by a script: `<` is a step of the server, which the page asks it for, and `>` one of the page. What comes of it is what the page has seen and what the server has.
async function answer({ port, path, protocols, steps, pause }) {
  const wait = (time) => new Promise((done) => setTimeout(done, time));
  const ask = async (what) => (await fetch(`http://127.0.0.1:${port}/-/${what}`)).text();
  const page = [];
  const hex = (data) => Array.from(new Uint8Array(data), (byte) => byte.toString(16).padStart(2, "0")).join("");
  let own;
  try {
    own = new WebSocket(`ws://127.0.0.1:${port}${path}`, protocols);
  } catch (error) {
    return { error: error.name };
  }
  own.binaryType = "arraybuffer";
  own.onopen = () => page.push(["open", own.protocol && `protocol=${own.protocol}`, own.extensions && `extensions=${own.extensions}`].filter(Boolean).join(" "));
  const many = (text, size) => (text.length > 64 && text === text.slice(0, size).repeat(text.length / size) ? `${text.slice(0, size)}*${text.length / size}` : text);
  own.onmessage = ({ data }) => page.push(typeof data === "string" ? `text ${many(data, 1)}` : `binary ${many(hex(data), 2)}`);
  own.onerror = () => page.push("fail");
  own.onclose = ({ code, reason, wasClean }) => page.push(`close ${code} ${wasClean ? "clean" : "unclean"}${reason && ` ${reason}`}`);
  for (const [number, step] of steps.entries()) {
    const [, side, what, rest] = /^([<>]) (\S+) ?(.*)$/s.exec(step);
    if (side === "<") await ask(`step/${number}`);
    else {
      try {
        if (what === "text") own.send(rest.replace(/^(.)\*(\d+)$/u, (_, one, count) => one.repeat(count)));
        else if (what === "binary") own.send(Uint8Array.from(rest.match(/../g) ?? [], (byte) => parseInt(byte, 16)));
        else if (rest === "") own.close();
        else own.close(Number(rest.split(" ")[0]), rest.split(" ").slice(1).join(" "));
      } catch {
        page.push("refused");
      }
    }
    await wait(pause);
  }
  // A browser may take its time to tell its page of an end that the server has seen.
  const seen = JSON.parse(await ask("seen"));
  for (let times = 0; seen.server.includes("end") && !page.some((own) => own.startsWith("close ")) && times < 100; times++) await wait(20);
  own.onopen = own.onmessage = own.onerror = own.onclose = null;
  own.close();
  return { page, ...seen };
}
