// mode: strict
// not yet: javascriptcore
// `finally` asks a promise for its constructor and that one for its species, and `then`, which it calls, does so once more (§27.2.5.3, §27.2.5.4). JavaScriptCore asks once when `finally` gets no function.
const asked = [];
const promise = Promise.resolve(1);
const constructor = { get [Symbol.species]() { asked.push('species'); return Promise; } };
Object.defineProperty(promise, 'constructor', { get() { asked.push('constructor'); return constructor; } });
for (const [name, value] of [['nothing', undefined], ['an object', {}], ['a function', () => {}]]) {
  asked.length = 0;
  promise.finally(value);
  log(name, asked.join());
}
asked.length = 0;
promise.then();
log('then', asked.join());
promise.then = (...operands) => { log('called with', operands.map((own) => typeof own).join()); return 5; };
log('another `then`', promise.finally());
/* v8, spidermonkey, test262:
"nothing" "constructor,species,constructor,species"
"an object" "constructor,species,constructor,species"
"a function" "constructor,species,constructor,species"
"then" "constructor,species"
"called with" "undefined,undefined"
"another `then`" 5
javascriptcore:
"nothing" "constructor,species"
"an object" "constructor,species"
"a function" "constructor,species,constructor,species"
"then" "constructor,species"
"called with" "undefined,undefined"
"another `then`" 5
*/
