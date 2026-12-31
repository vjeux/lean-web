// mode: strict
// not yet: v8
// `Array.fromAsync` closes an iterator once when one of its values rejects, where the value is waited for (§27.1.5.4), and not at all when `next` itself fails (§23.1.2.2, §7.4.6). V8 closes it twice when a value
// rejects or `next` throws, and an async iterator whose `next` fails once. What the function does is no difference.
const closed = [];
const of = (label, next, name = Symbol.iterator) => ({ [name]() { return this; }, next, return() { closed.push(label); return {}; } });
const value = (make) => () => ({ done: false, value: make() });
const no = () => { throw 'no'; };
const all = {
  'a value rejects': (label) => Array.fromAsync(of(label, value(() => Promise.reject('no')))),
  'next throws': (label) => Array.fromAsync(of(label, no)),
  'an async next rejects': (label) => Array.fromAsync(of(label, () => Promise.reject('no'), Symbol.asyncIterator)),
  'an async next throws': (label) => Array.fromAsync(of(label, no, Symbol.asyncIterator)),
  'the function throws': (label) => Array.fromAsync(of(label, value(() => 1)), no),
};
(async () => {
  for (const [label, run] of Object.entries(all)) await run(label).catch(() => 0);
  for (const label of Object.keys(all)) log(label, closed.filter((one) => one === label).length);
})();
/* v8:
"a value rejects" 2
"next throws" 2
"an async next rejects" 1
"an async next throws" 1
"the function throws" 1
spidermonkey, javascriptcore, test262:
"a value rejects" 1
"next throws" 0
"an async next rejects" 0
"an async next throws" 0
"the function throws" 1
*/
