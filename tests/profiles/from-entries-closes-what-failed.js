// not yet: v8
// An iterator that fails by itself is not closed (§7.4.10, §24.1.1.2): its `next` throws, is none or gives no object, or `done` or `value` throws. `Object.fromEntries` closes it in V8, and `new Map` does not.
const fails = () => { throw 'mine'; };
const all = { 'next throws': fails, 'no next': undefined, 'next gives a number': () => 5, 'done throws': () => ({ get done() { throw 'mine'; } }), 'value throws': () => ({ get value() { throw 'mine'; } }) };
for (const [label, next] of Object.entries(all)) {
  for (const make of [Object.fromEntries, (entries) => new Map(entries), (entries) => new Set(entries)]) {
    const asked = [];
    try { make({ [Symbol.iterator]: () => ({ next, get return() { asked.push('return'); return undefined; } }) }); } catch (error) { asked.push(error.name ?? error); }
    log(label, ...asked);
  }
}
/* v8:
"next throws" "return" "mine"
"next throws" "mine"
"next throws" "mine"
"no next" "return" "TypeError"
"no next" "TypeError"
"no next" "TypeError"
"next gives a number" "return" "TypeError"
"next gives a number" "TypeError"
"next gives a number" "TypeError"
"done throws" "return" "mine"
"done throws" "mine"
"done throws" "mine"
"value throws" "return" "mine"
"value throws" "mine"
"value throws" "mine"
spidermonkey, javascriptcore, test262:
"next throws" "mine"
"next throws" "mine"
"next throws" "mine"
"no next" "TypeError"
"no next" "TypeError"
"no next" "TypeError"
"next gives a number" "TypeError"
"next gives a number" "TypeError"
"next gives a number" "TypeError"
"done throws" "mine"
"done throws" "mine"
"done throws" "mine"
"value throws" "mine"
"value throws" "mine"
"value throws" "mine"
*/
