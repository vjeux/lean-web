// not yet: v8
// `Array.fromAsync` closes an iterator once when its function throws (§23.1.2.2, §7.4.11). V8 takes an error of the close itself for a reason to close it again, so a program with a `return` that always throws never goes on.
// Here it stops throwing after a hundred times.
let times = 0;
const values = (key) => ({ [key]: () => ({ next: () => ({ done: false, value: 1 }), return() { times += 1; if (times < 100) throw 'second'; return {}; } }) });
(async () => {
  for (const key of [Symbol.iterator, Symbol.asyncIterator]) {
    times = 0;
    try { await Array.fromAsync(values(key), () => { throw 'first'; }); } catch { log(String(key), times); }
  }
})();
/* v8:
"Symbol(Symbol.iterator)" 100
spidermonkey, javascriptcore, test262:
"Symbol(Symbol.iterator)" 1
"Symbol(Symbol.asyncIterator)" 1
*/
