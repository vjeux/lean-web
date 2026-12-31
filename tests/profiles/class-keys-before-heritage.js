// mode: strict
// not yet: v8
// What a class extends is looked at first: whether it is a constructor, and then its `prototype`, which is asked for (§15.7.14). V8 computes the names of the elements before.
const keys = (parent) => { try { class A extends parent { [prim('key', 'a')] = 1; } } catch (error) { log(error.name); } };
keys(0);
keys(trace('parent', class { }));
keys(class { });
/* v8:
"key" "string"
"TypeError"
"key" "string"
"parent" "get" "prototype"
"key" "string"
spidermonkey, javascriptcore, test262:
"TypeError"
"parent" "get" "prototype"
"key" "string"
"key" "string"
*/
