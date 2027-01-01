// not yet: v8, spidermonkey
// A species constructor of an array of Numbers has to give one of Numbers, and that is asked as soon as it has given one (§23.2.4.3). V8 and SpiderMonkey call the function of `map` first, and throw when they
// write what it gives; `filter` has called it for all elements anyway. V8 doesn't ask at all where nothing is written.
const into = (kind, own) => Object.assign(own, { constructor: { [Symbol.species]: kind } });
for (const [label, call] of Object.entries({
  'map': (own, f) => own.map(f), 'map of none': (own, f) => into(BigInt64Array, new Int8Array(0)).map(f), 'filter': (own, f) => own.filter(f), 'slice': (own) => own.slice(), 'slice of none': (own) => own.slice(1, 1),
})) {
  let times = 0;
  try { log(label, call(into(BigInt64Array, new Int8Array(2)), () => { times += 1; return 1n; }).length, times); } catch (error) { log(label, error.name, times); }
}
/* v8:
"map" 2 2
"map of none" 0 0
"filter" "TypeError" 2
"slice" "TypeError" 0
"slice of none" 0 0
spidermonkey:
"map" 2 2
"map of none" 0 0
"filter" "TypeError" 2
"slice" "TypeError" 0
"slice of none" "TypeError" 0
javascriptcore, test262:
"map" "TypeError" 0
"map of none" "TypeError" 0
"filter" "TypeError" 2
"slice" "TypeError" 0
"slice of none" "TypeError" 0
*/
