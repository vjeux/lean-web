// not yet: javascriptcore
// An assignment to a name that the object of a `with` has writes its property and does not read it (§13.15.2, §9.1.1.2.5). JavaScriptCore reads it first when the assignment stands in a `with` and in the code of an
// `eval`, whichever is around the other, and a `let`, `const`, `class` or `catch` around both declares the same name. It does as the standard for a `var`, a function, a `for-in`, and without the `eval`.
const seen = [];
const object = { get b() { seen.push('get'); return 1; }, set b(value) { seen.push('set'); } };
for (const code of ['let b; eval("with (object) { b = 1; }")', 'let b; with (object) { eval("b = 1"); }', 'let b; eval("with (object) { [b] = [1]; }")', 'let b; eval("with (object) { (() => { b = 1; })(); }")', 'try { throw 0; } catch (b) { eval("with (object) { b = 1; }"); }',
  'const b = 0; eval("with (object) { b = 1; }")', 'class b { } eval("with (object) { b = 1; }")', 'var b; eval("with (object) { b = 1; }")', 'function b() { } eval("with (object) { b = 1; }")', 'let b; eval("with (object) { for (b in { x: 1 }); }")', 'let b; with (object) { b = 1; }', 'eval("let b; with (object) { b = 1; }")', 'let b; eval("with (object) { b += 1; }")']) {
  seen.length = 0;
  new Function('object', code)(object);
  log(code, ...seen);
}
/* v8, spidermonkey, test262:
"let b; eval(\"with (object) { b = 1; }\")" "set"
"let b; with (object) { eval(\"b = 1\"); }" "set"
"let b; eval(\"with (object) { [b] = [1]; }\")" "set"
"let b; eval(\"with (object) { (() => { b = 1; })(); }\")" "set"
"try { throw 0; } catch (b) { eval(\"with (object) { b = 1; }\"); }" "set"
"const b = 0; eval(\"with (object) { b = 1; }\")" "set"
"class b { } eval(\"with (object) { b = 1; }\")" "set"
"var b; eval(\"with (object) { b = 1; }\")" "set"
"function b() { } eval(\"with (object) { b = 1; }\")" "set"
"let b; eval(\"with (object) { for (b in { x: 1 }); }\")" "set"
"let b; with (object) { b = 1; }" "set"
"eval(\"let b; with (object) { b = 1; }\")" "set"
"let b; eval(\"with (object) { b += 1; }\")" "get" "set"
javascriptcore:
"let b; eval(\"with (object) { b = 1; }\")" "get" "set"
"let b; with (object) { eval(\"b = 1\"); }" "get" "set"
"let b; eval(\"with (object) { [b] = [1]; }\")" "get" "set"
"let b; eval(\"with (object) { (() => { b = 1; })(); }\")" "get" "set"
"try { throw 0; } catch (b) { eval(\"with (object) { b = 1; }\"); }" "get" "set"
"const b = 0; eval(\"with (object) { b = 1; }\")" "get" "set"
"class b { } eval(\"with (object) { b = 1; }\")" "get" "set"
"var b; eval(\"with (object) { b = 1; }\")" "set"
"function b() { } eval(\"with (object) { b = 1; }\")" "set"
"let b; eval(\"with (object) { for (b in { x: 1 }); }\")" "set"
"let b; with (object) { b = 1; }" "set"
"eval(\"let b; with (object) { b = 1; }\")" "set"
"let b; eval(\"with (object) { b += 1; }\")" "get" "set"
*/
