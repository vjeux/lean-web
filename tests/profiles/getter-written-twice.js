// mode: strict
// not yet: javascriptcore
// A property keeps its place when it is written again (§13.2.5.6, §15.4.5). In JavaScriptCore a getter or a setter moves when the same one comes twice, in an object and in a class, and not when its key is in brackets.
const keys = (object) => log(Reflect.ownKeys(object).join(' '));
keys({ get a() { }, b: 1, get a() { } });
keys({ set a(value) { }, b: 1, set a(value) { } });
keys({ get a() { }, b: 1, set a(value) { } });
keys({ get ['a']() { }, b: 1, get ['a']() { } });
keys(class { get a() { } b() { } get a() { } }.prototype);
/* v8, spidermonkey, test262:
"a b"
"a b"
"a b"
"a b"
"constructor a b"
javascriptcore:
"b a"
"b a"
"a b"
"a b"
"constructor b a"
*/
