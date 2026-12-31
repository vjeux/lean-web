// not yet: javascriptcore
// A parameter cannot be deleted (§9.1.1.1.7), and `delete` says *false*. In JavaScriptCore it says *true* when the function, or an arrow function in it, uses `arguments` for more than its length; the parameter
// keeps its value. It is as it should be in an arrow function, in a generator, with an `eval` in the function, and for a parameter that another function uses.
for (const code of ['function (a) { const kept = arguments; return delete a; }', 'function (a) { arguments[0] = 1; return delete a; }', 'function (a) { (() => arguments)(); return delete a; }',
  'function (a) { arguments; return [delete a, a].join(); }', 'function (a) { return delete a; }', 'function (a) { arguments.length; return delete a; }', 'function (a) { arguments; eval(""); return delete a; }',
  'function (a) { arguments; () => a; return delete a; }', '(a) => delete a', 'function (a) { return (function* (b) { arguments; yield delete b; })(a).next().value; }']) log(code, new Function(`return (${code})(1);`)());
/* v8, spidermonkey, test262:
"function (a) { const kept = arguments; return delete a; }" false
"function (a) { arguments[0] = 1; return delete a; }" false
"function (a) { (() => arguments)(); return delete a; }" false
"function (a) { arguments; return [delete a, a].join(); }" "false,1"
"function (a) { return delete a; }" false
"function (a) { arguments.length; return delete a; }" false
"function (a) { arguments; eval(\"\"); return delete a; }" false
"function (a) { arguments; () => a; return delete a; }" false
"(a) => delete a" false
"function (a) { return (function* (b) { arguments; yield delete b; })(a).next().value; }" false
javascriptcore:
"function (a) { const kept = arguments; return delete a; }" true
"function (a) { arguments[0] = 1; return delete a; }" true
"function (a) { (() => arguments)(); return delete a; }" true
"function (a) { arguments; return [delete a, a].join(); }" "true,1"
"function (a) { return delete a; }" false
"function (a) { arguments.length; return delete a; }" false
"function (a) { arguments; eval(\"\"); return delete a; }" false
"function (a) { arguments; () => a; return delete a; }" false
"(a) => delete a" false
"function (a) { return (function* (b) { arguments; yield delete b; })(a).next().value; }" false
*/
