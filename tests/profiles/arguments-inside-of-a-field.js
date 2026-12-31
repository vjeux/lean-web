// not yet: javascriptcore
// `arguments` is not allowed in the initializer of a field, but in a function there it is, also in its parameters (§15.7.1). JavaScriptCore refuses it in the parameters of a function, a method, a constructor or a
// setter there. It takes it in the parameters of a function that is inside of such a function, in those of the class's own methods, and in those of a function in its static block.
const read = (text) => { try { new Function(text); return 'accepted'; } catch (error) { return error.name; } };
for (const field of ['a = function (b = arguments) { }', 'a = { m(b = arguments) { } }', 'a = { set m(b = arguments) { } }', 'a = class { m(b = arguments) { } }', 'a = class { constructor(b = arguments) { } }',
  'a = class { static { (function (b = arguments) { }); } }', 'static { (function (b = arguments) { }); }', 'a = function () { arguments; }', 'a = function () { return function (b = arguments) { }; }', 'm(b = arguments) { }', 'a = arguments', 'a = (b = arguments) => b'])
  log(field, read(`class A { ${field} }`));
/* v8, spidermonkey, test262:
"a = function (b = arguments) { }" "accepted"
"a = { m(b = arguments) { } }" "accepted"
"a = { set m(b = arguments) { } }" "accepted"
"a = class { m(b = arguments) { } }" "accepted"
"a = class { constructor(b = arguments) { } }" "accepted"
"a = class { static { (function (b = arguments) { }); } }" "accepted"
"static { (function (b = arguments) { }); }" "accepted"
"a = function () { arguments; }" "accepted"
"a = function () { return function (b = arguments) { }; }" "accepted"
"m(b = arguments) { }" "accepted"
"a = arguments" "SyntaxError"
"a = (b = arguments) => b" "SyntaxError"
javascriptcore:
"a = function (b = arguments) { }" "SyntaxError"
"a = { m(b = arguments) { } }" "SyntaxError"
"a = { set m(b = arguments) { } }" "SyntaxError"
"a = class { m(b = arguments) { } }" "SyntaxError"
"a = class { constructor(b = arguments) { } }" "SyntaxError"
"a = class { static { (function (b = arguments) { }); } }" "SyntaxError"
"static { (function (b = arguments) { }); }" "accepted"
"a = function () { arguments; }" "accepted"
"a = function () { return function (b = arguments) { }; }" "accepted"
"m(b = arguments) { }" "accepted"
"a = arguments" "SyntaxError"
"a = (b = arguments) => b" "SyntaxError"
*/
