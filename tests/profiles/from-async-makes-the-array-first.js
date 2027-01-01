// not yet: v8, spidermonkey
// `Array.fromAsync` gets the iterator before it makes the array (§23.1.2.2). SpiderMonkey makes the array before it calls the method that gives the iterator.
const asked = [];
const kind = function () { asked.push('new'); };
Array.fromAsync.call(kind, { get [Symbol.iterator]() { asked.push('method'); return () => { asked.push('call'); return { get next() { asked.push('next'); return () => ({ done: true }); } }; }; } }).then(() => log(...asked));
/* v8:
"method" "call" "next" "next" "new"
spidermonkey:
"method" "new" "call" "next"
javascriptcore, test262:
"method" "call" "next" "new"
*/
