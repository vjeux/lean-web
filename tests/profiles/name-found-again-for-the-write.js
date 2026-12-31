// not yet: v8, javascriptcore
// An assignment finds what its left side names before it evaluates the right side (§13.15.2), and writes there, though the name is gone from there by then; a name in a pattern is found before its value is asked for and
// before its default is evaluated (§13.15.5.3, §13.15.5.5, §13.15.5.6). V8 looks for the name a second time, and JavaScriptCore for one in a pattern. What the whole pattern takes its values from, and a key in it, come first everywhere.
const object = { z: 1 };
log(new Function('object', 'let z = 0; with (object) { z = (delete object.z, 5); } return [z, object.z].join();')(object));
const later = {};
log(new Function('object', 'let z = 0; with (object) { z = (object.z = 1, 5); } return [z, object.z].join();')(later));
log(new Function("var x = 1; function f() { x = (eval('var x = 5'), 2); return x; } return [f(), x].join();")());
log(new Function("eval('var fresh = 1'); fresh = (delete fresh, 0); return Object.hasOwn(globalThis, 'fresh');")());
for (const pattern of ['[z = (delete object.z, 5)] = []', '({ z = (delete object.z, 5) } = {})', '({ z } = { get z() { delete object.z; return 5; } })', '[z] = (delete object.z, [5])', "({ [(delete object.z, 'a')]: z } = { a: 5 })"]) {
  log(pattern, new Function('object', `let z = 0; with (object) { ${pattern}; } return [z, object.z].join();`)({ z: 1 }));
}
for (const pattern of ["[x = (eval('var x = 5'), 2)] = []", "[[x] = (eval('var x = 5'), [2])] = []", "[x] = (eval('var x = 5'), [2])"]) {
  log(pattern, new Function(`var x = 1; function f() { ${pattern}; return x; } return [f(), x].join();`)());
}
/* v8:
"5,"
"0,5"
"2,1"
true
"[z = (delete object.z, 5)] = []" "5,"
"({ z = (delete object.z, 5) } = {})" "5,"
"({ z } = { get z() { delete object.z; return 5; } })" "5,"
"[z] = (delete object.z, [5])" "5,"
"({ [(delete object.z, 'a')]: z } = { a: 5 })" "5,"
"[x = (eval('var x = 5'), 2)] = []" "2,1"
"[[x] = (eval('var x = 5'), [2])] = []" "2,1"
"[x] = (eval('var x = 5'), [2])" "2,1"
spidermonkey, test262:
"0,5"
"5,1"
"5,2"
false
"[z = (delete object.z, 5)] = []" "0,5"
"({ z = (delete object.z, 5) } = {})" "0,5"
"({ z } = { get z() { delete object.z; return 5; } })" "0,5"
"[z] = (delete object.z, [5])" "5,"
"({ [(delete object.z, 'a')]: z } = { a: 5 })" "5,"
"[x = (eval('var x = 5'), 2)] = []" "5,2"
"[[x] = (eval('var x = 5'), [2])] = []" "2,1"
"[x] = (eval('var x = 5'), [2])" "2,1"
javascriptcore:
"0,5"
"5,1"
"5,2"
false
"[z = (delete object.z, 5)] = []" "5,"
"({ z = (delete object.z, 5) } = {})" "5,"
"({ z } = { get z() { delete object.z; return 5; } })" "5,"
"[z] = (delete object.z, [5])" "5,"
"({ [(delete object.z, 'a')]: z } = { a: 5 })" "5,"
"[x = (eval('var x = 5'), 2)] = []" "2,1"
"[[x] = (eval('var x = 5'), [2])] = []" "2,1"
"[x] = (eval('var x = 5'), [2])" "2,1"
*/
