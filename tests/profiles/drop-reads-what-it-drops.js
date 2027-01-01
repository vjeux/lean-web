// not yet: spidermonkey
// `drop` only steps over the elements that it drops, and does not read their values (§27.1.4.2). SpiderMonkey reads them.
let n = 0;
const values = { __proto__: Iterator.prototype, next: () => { const own = (n += 1); return { done: false, get value() { log('value', own); return own; } }; } };
log(values.drop(2).next().value);
/* v8, javascriptcore, test262:
"value" 3
3
spidermonkey:
"value" 1
"value" 2
"value" 3
3
*/
