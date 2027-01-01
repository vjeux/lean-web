// not yet: javascriptcore
// What a generator gives while it is in a `yield*` is the very object that the inner iterator gave, and nobody reads its value (§15.5.5, §27.5.3.7). JavaScriptCore reads the value and makes an object of its own.
const inner = [];
const values = { [Symbol.iterator]: () => ({ next() { const result = { done: false, get value() { log('value'); return 1; }, more: 2 }; inner.push(result); return result; } }) };
const generator = (function* () { yield* values; })();
const result = generator.next();
log(result === inner[0], result);
/* v8, spidermonkey, test262:
true { done: false value: get more: 2 }
javascriptcore:
"value"
false { value: 1 done: false }
*/
