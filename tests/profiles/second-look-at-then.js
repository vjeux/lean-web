// not yet: spidermonkey
// Each time that a promise is resolved with an object, the object is asked for `then` (§27.2.1.3): here once for the first promise, and once for the one that `then` or `catch` gives. SpiderMonkey leaves the second
// one out when nothing holds that promise. It asks where another function makes the promise: an async function, `new Promise`, `Promise.try` and `finally`.
const all = {
  'catch, kept': (object) => Promise.resolve(object).catch(() => {}),
  'catch, let go': (object) => { Promise.resolve(object).catch(() => {}); },
  'then, let go': (object) => { Promise.resolve(object).then((value) => value); },
  'what a function gives, let go': (object) => { Promise.resolve().then(() => object); },
  'finally, let go': (object) => { Promise.resolve().finally(() => object); },
  'an async function, let go': (object) => { (async () => object)(); },
  'new Promise, let go': (object) => { new Promise((resolve) => resolve(object)); },
  'Promise.try, let go': (object) => { Promise.try(() => object); },
};
const kept = [], times = {};
for (const [label, use] of Object.entries(all)) { times[label] = 0; kept.push(use({ get then() { times[label] += 1; return undefined; } })); }
let jobs = 0;
(function wait() { jobs += 1; if (jobs < 20) Promise.resolve().then(wait); else for (const label of Object.keys(all)) log(label, times[label]); })();
/* v8, javascriptcore, test262:
"catch, kept" 2
"catch, let go" 2
"then, let go" 2
"what a function gives, let go" 1
"finally, let go" 1
"an async function, let go" 1
"new Promise, let go" 1
"Promise.try, let go" 1
spidermonkey:
"catch, kept" 2
"catch, let go" 1
"then, let go" 1
"what a function gives, let go" 0
"finally, let go" 1
"an async function, let go" 1
"new Promise, let go" 1
"Promise.try, let go" 1
*/
