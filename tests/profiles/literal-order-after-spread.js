// mode: strict
// not yet: v8
// An object literal defines its properties as they are written (§13.2.5.6). When there is a spread before them, V8 puts an accessor behind the data properties that follow it, unless its key is in brackets.
const keys = (object) => log(Reflect.ownKeys(object).join(' '));
keys({ ...{}, set a(value) {}, b: 1 });
keys({ ...{}, get a() { }, b: 1, c() { } });
keys({ ...{}, get ['a']() { }, b: 1 });
keys({ set a(value) {}, b: 1, ...{} });
/* v8:
"b a"
"b c a"
"a b"
"a b"
spidermonkey, javascriptcore, test262:
"a b"
"a b c"
"a b"
"a b"
*/
