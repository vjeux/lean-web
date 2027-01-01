// not yet: javascriptcore
// `includes` of an iterator reads the values of the elements that it skips, too (§27.1.4.7 of the draft after ES2026). JavaScriptCore steps over them, and V8 has no such function.
let n = 0;
const values = { __proto__: Iterator.prototype, next: () => { const own = (n += 1); return { done: own > 3, get value() { log('value', own); return own; } }; } };
if (values.includes) log(values.includes(1, 2));
/* v8:
spidermonkey, test262:
"value" 1
"value" 2
"value" 3
false
javascriptcore:
"value" 3
false
*/
