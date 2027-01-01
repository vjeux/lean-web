// not yet: v8
// Where a loop with `await` or a `yield*` of an async generator goes over an iterator that is not async, and this fails by itself, it is not closed (§27.1.6.2.1, §27.1.6.4). V8 closes it.
const fails = () => { throw 'mine'; };
const all = { 'next throws': fails, 'next gives a number': () => 5, 'done throws': () => ({ get done() { throw 'mine'; } }), 'value throws': () => ({ done: false, get value() { throw 'mine'; } }), 'a value rejects': () => ({ done: false, value: Promise.reject('mine') }) };
const go = async (label, next, over) => {
  const asked = [];
  try { await over({ [Symbol.iterator]: () => ({ next, get return() { asked.push('return'); return undefined; } }) }); } catch (error) { asked.push(error.name ?? error); }
  log(label, ...asked);
};
(async () => {
  for (const [label, next] of Object.entries(all)) {
    await go(label, next, async (values) => { for await (const value of values); });
    await go(label, next, (values) => (async function* () { yield* values; })().next());
  }
})();
/* v8:
"next throws" "return" "mine"
"next throws" "return" "mine"
"next gives a number" "return" "TypeError"
"next gives a number" "return" "TypeError"
"done throws" "return" "mine"
"done throws" "return" "mine"
"value throws" "return" "mine"
"value throws" "return" "mine"
"a value rejects" "return" "mine"
"a value rejects" "return" "mine"
spidermonkey, javascriptcore, test262:
"next throws" "mine"
"next throws" "mine"
"next gives a number" "TypeError"
"next gives a number" "TypeError"
"done throws" "mine"
"done throws" "mine"
"value throws" "mine"
"value throws" "mine"
"a value rejects" "return" "mine"
"a value rejects" "return" "mine"
*/
