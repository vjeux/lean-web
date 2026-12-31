// mode: strict
// not yet: v8
// A property keeps its place when it is written again (§13.2.5.6). In V8 it moves to the later one when there is a spread before both, also for a method, and not when a key of the two is in brackets.
const keys = (object) => log(Reflect.ownKeys(object).join(' '));
keys({ ...{}, a: 1, b: 2, a: 3 });
keys({ ...{}, a: 1, b: 2, a() { } });
keys({ ...{}, ['a']: 1, b: 2, a: 3 });
keys({ ...{}, a: 1, b: 2, ['a']: 3 });
keys({ a: 1, b: 2, a: 3, ...{} });
keys({ ...{ a: 1 }, b: 2, a: 3 });
/* v8:
"b a"
"b a"
"a b"
"a b"
"a b"
"a b"
spidermonkey, javascriptcore, test262:
"a b"
"a b"
"a b"
"a b"
"a b"
"a b"
*/
