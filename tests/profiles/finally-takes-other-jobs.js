// mode: strict
// not yet: javascriptcore
// After how many jobs the promise of `finally` is settled follows from the standard's steps (§27.2.5.3), and so does how often the value is asked for `then`: once when the promise gets it, once for the promise
// that waits for what the function gives, and once more for the last one. JavaScriptCore takes fewer jobs, and asks one time less, when the function returns.
const after = (label, promise) => {
  let jobs = 0;
  const count = () => { jobs += 1; if (jobs < 9) Promise.resolve().then(count); };
  promise.then(() => log(label, jobs), () => log(label, jobs));
  count();
};
after('a function', Promise.resolve().finally(() => { }));
after('a rejected promise', Promise.reject().finally(() => { }));
after('a function that throws', Promise.resolve().finally(() => { throw 0; }));
after('no function', Promise.resolve().finally(0));
const asked = (label, use) => {
  let times = 0;
  use(Promise.resolve({ get then() { times += 1; return undefined; } })).then(() => log(label, times));
};
asked('then', (promise) => promise.then((value) => value));
asked('finally', (promise) => promise.finally(() => { }));
/* v8, spidermonkey, test262:
"a function that throws" 2
"no function" 2
"then" 2
"a function" 4
"a rejected promise" 4
"finally" 3
javascriptcore:
"a function" 2
"a rejected promise" 2
"a function that throws" 2
"no function" 2
"then" 2
"finally" 2
*/
