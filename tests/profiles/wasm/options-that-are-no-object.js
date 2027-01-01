// not yet: v8, spidermonkey, javascriptcore
// The options of `validate`, `Module`, `compile` and `instantiate` are a dictionary, so a number is a TypeError (Web IDL §3.2.17, step 1), by which the promise of the last two is rejected (§3.7.7): a call of them never throws.
const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0);
const { validate, Module, compile, instantiate } = WebAssembly;
const called = (f) => { try { return f(); } catch (error) { return `throws ${error.name}`; } };
const isPromise = (value) => (value instanceof Promise ? (value.catch(() => {}), "a promise") : value);
log(called(() => validate(bytes, 1)), called(() => new Module(bytes, 1) instanceof Module));
log(isPromise(called(() => compile(bytes, 1))), isPromise(called(() => instantiate(bytes, {}, 1))));
log(called(() => validate(bytes, undefined)), called(() => validate(bytes, null)), called(() => validate(bytes, () => {})));
/* v8:
true true
"a promise" "a promise"
true true true
spidermonkey:
"throws TypeError" "throws TypeError"
"a promise" "throws TypeError"
true true true
javascriptcore:
"throws TypeError" "throws TypeError"
"a promise" "a promise"
true "throws TypeError" true
test262:
throws ReferenceError
*/
