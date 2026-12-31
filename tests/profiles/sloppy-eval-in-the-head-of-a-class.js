// not yet: javascriptcore
// All parts of a class are strict mode code (§11.2.2), what it extends and its keys too, so the code of an `eval` there is strict (§19.2.1.1). In JavaScriptCore it is sloppy code in these two places when the code
// around the class is: a `with`, an octal number and `delete a` are taken, and a `var` gets out. It is strict in methods and fields, and the code there itself is strict everywhere.
const kind = "(function () { return this === undefined ? 'strict' : 'sloppy'; })()";
const all = {
  'extends': `let r; class A extends (r = eval(kind), Object) { } return r;`, 'a key': `let r; class A { [(r = eval(kind), 'k')]() { } } return r;`, 'the key of a field': `let r; class A { static [(r = eval(kind), 'k')] = 1; } return r;`,
  'a field': 'return class { static k = eval(kind); }.k;', 'a method': 'return class { static k() { return eval(kind); } }.k();', 'no eval': `let r; class A extends (r = ${kind}, Object) { } return r;`,
  'an eval that is not direct': 'let r; class A extends (r = (0, eval)(kind), Object) { } return r;', 'a class in strict code': "'use strict'; let r; class A extends (r = eval(kind), Object) { } return r;",
  'a var': "class A extends (eval('var leaked = 1'), Object) { } return typeof leaked;", 'a with': "class A extends (eval('with ({}) { }'), Object) { } return 'taken';",
};
for (const [label, code] of Object.entries(all)) {
  let result;
  try { result = new Function('kind', code)(kind); } catch (error) { result = error.name; }
  log(label, result);
}
/* v8, spidermonkey, test262:
"extends" "strict"
"a key" "strict"
"the key of a field" "strict"
"a field" "strict"
"a method" "strict"
"no eval" "strict"
"an eval that is not direct" "sloppy"
"a class in strict code" "strict"
"a var" "undefined"
"a with" "SyntaxError"
javascriptcore:
"extends" "sloppy"
"a key" "sloppy"
"the key of a field" "sloppy"
"a field" "strict"
"a method" "strict"
"no eval" "strict"
"an eval that is not direct" "sloppy"
"a class in strict code" "strict"
"a var" "number"
"a with" "taken"
*/
