// mode: strict
// not yet: v8
// After how many jobs the promise of `Array.fromAsync` is rejected follows from the standard's steps (§23.1.2.2). In V8 it is one more when an iterator throws or a value rejects, and two more when the iterator that
// throws has a `return`, which V8 calls then (from-async-closes-twice). It is as it should be for an async iterator that rejects, when the function throws, and when nothing fails.
const after = (label, promise) => {
  let jobs = 0;
  const count = () => { jobs += 1; if (jobs < 15) Promise.resolve().then(count); };
  promise.then(() => log(label, 'fulfilled after', jobs), () => log(label, 'rejected after', jobs));
  count();
};
const no = () => { throw 'no'; };
after('an iterator that throws', Array.fromAsync({ [Symbol.iterator]: () => ({ next: no }) }));
after('one that throws and has a return', Array.fromAsync({ [Symbol.iterator]: () => ({ next: no, return: () => ({}) }) }));
after('a value that rejects', Array.fromAsync([1, Promise.reject('no')]));
after('an async iterator that rejects', Array.fromAsync({ [Symbol.asyncIterator]: () => ({ next: () => Promise.reject('no') }) }));
after('a function that throws', Array.fromAsync([1], no));
after('two values', Array.fromAsync([1, 2]));
/* v8:
"an async iterator that rejects" "rejected after" 2
"an iterator that throws" "rejected after" 3
"one that throws and has a return" "rejected after" 4
"a function that throws" "rejected after" 4
"a value that rejects" "rejected after" 6
"two values" "fulfilled after" 7
spidermonkey, javascriptcore, test262:
"an iterator that throws" "rejected after" 2
"one that throws and has a return" "rejected after" 2
"an async iterator that rejects" "rejected after" 2
"a function that throws" "rejected after" 4
"a value that rejects" "rejected after" 5
"two values" "fulfilled after" 7
*/
