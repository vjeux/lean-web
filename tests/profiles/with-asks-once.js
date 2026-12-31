// not yet: v8, spidermonkey, javascriptcore
// The object of a `with` is asked whether it has a name when the name is resolved, and a second time before the property is read (§9.1.1.2.6) or written (§9.1.1.2.5). V8 never asks the second time, and looks a name
// that is read and then written up twice. SpiderMonkey asks before it reads for a call, `+=`, `++` and `??=`, and JavaScriptCore before it writes.
const seen = [];
const says = (what, of) => (target, key, ...more) => { seen.push(typeof key === 'symbol' ? 'unscopables' : `${what} ${key}`); return of(target, key, ...more); };
const object = new Proxy({ x: 1, f() { } }, { has: says('has', Reflect.has), get: says('get', Reflect.get), set: says('set', (target, key, value) => { target[key] = value; return true; }), deleteProperty: says('delete', () => true) });
for (const code of ['x', 'typeof x', 'f()', 'x = 2', '[x] = [2]', 'x += 2', 'x++', 'x ??= 2', 'delete x', 'missing = 2']) {
  seen.length = 0;
  new Function('object', `var missing; with (object) { ${code}; }`)(object);
  log(code, ...seen);
}
/* v8:
"x" "has x" "unscopables" "get x"
"typeof x" "has x" "unscopables" "get x"
"f()" "has f" "unscopables" "get f"
"x = 2" "has x" "unscopables" "set x"
"[x] = [2]" "has x" "unscopables" "set x"
"x += 2" "has x" "unscopables" "get x" "has x" "unscopables" "set x"
"x++" "has x" "unscopables" "get x" "has x" "unscopables" "set x"
"x ??= 2" "has x" "unscopables" "get x"
"delete x" "has x" "unscopables" "delete x"
"missing = 2" "has missing"
spidermonkey:
"x" "has x" "unscopables" "get x"
"typeof x" "has x" "unscopables" "get x"
"f()" "has f" "unscopables" "has f" "get f"
"x = 2" "has x" "unscopables" "set x"
"[x] = [2]" "has x" "unscopables" "set x"
"x += 2" "has x" "unscopables" "has x" "get x" "set x"
"x++" "has x" "unscopables" "has x" "get x" "set x"
"x ??= 2" "has x" "unscopables" "has x" "get x"
"delete x" "has x" "unscopables" "delete x"
"missing = 2" "has missing"
javascriptcore:
"x" "has x" "unscopables" "get x"
"typeof x" "has x" "unscopables" "get x"
"f()" "has f" "unscopables" "get f"
"x = 2" "has x" "unscopables" "has x" "set x"
"[x] = [2]" "has x" "unscopables" "has x" "set x"
"x += 2" "has x" "unscopables" "get x" "has x" "set x"
"x++" "has x" "unscopables" "get x" "has x" "set x"
"x ??= 2" "has x" "unscopables" "get x"
"delete x" "has x" "unscopables" "delete x"
"missing = 2" "has missing"
test262:
"x" "has x" "unscopables" "has x" "get x"
"typeof x" "has x" "unscopables" "has x" "get x"
"f()" "has f" "unscopables" "has f" "get f"
"x = 2" "has x" "unscopables" "has x" "set x"
"[x] = [2]" "has x" "unscopables" "has x" "set x"
"x += 2" "has x" "unscopables" "has x" "get x" "has x" "set x"
"x++" "has x" "unscopables" "has x" "get x" "has x" "set x"
"x ??= 2" "has x" "unscopables" "has x" "get x"
"delete x" "has x" "unscopables" "delete x"
"missing = 2" "has missing"
*/
