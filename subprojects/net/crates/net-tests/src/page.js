// What a page gets of a server: the text of its answer, or nothing when the connection ends before that.
async function answer(address) {
  try {
    return await (await fetch(address, { cache: "no-store" })).text();
  } catch {
    return null;
  }
}
