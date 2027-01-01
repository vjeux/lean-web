// not yet: v8, spidermonkey
// When a loop is left by an error and closing the iterator fails as well, the first error stands (§7.4.11, §7.4.13). In SpiderMonkey the second one does where the iterator is not async and the loop has `await`, and in
// `Array.fromAsync`, where V8 closes it again and again (`from-async-closes-for-ever`).
const values = (key) => ({ [key]: () => ({ n: 0, next() { this.n += 1; return { done: this.n > 2, value: this.n }; }, return() { if (times++ < 5) throw 'second'; return {}; } }) });
let times = 0;
const first = () => { throw 'first'; };
const go = async (label, call) => { times = 0; try { log(label, await call()); } catch (error) { log(label, error); } };
(async () => {
  await go('for await, sync', async () => { for await (const value of values(Symbol.iterator)) first(); });
  await go('for await, async', async () => { for await (const value of values(Symbol.asyncIterator)) first(); });
  await go('for', async () => { for (const value of values(Symbol.iterator)) first(); });
  await go('fromAsync, sync', () => Array.fromAsync(values(Symbol.iterator), first));
  await go('fromAsync, async', () => Array.fromAsync(values(Symbol.asyncIterator), first));
})();
/* v8:
"for await, sync" "first"
"for await, async" "first"
"for" "first"
"fromAsync, sync" "second"
spidermonkey:
"for await, sync" "second"
"for await, async" "first"
"for" "first"
"fromAsync, sync" "second"
"fromAsync, async" "first"
javascriptcore, test262:
"for await, sync" "first"
"for await, async" "first"
"for" "first"
"fromAsync, sync" "first"
"fromAsync, async" "first"
*/
