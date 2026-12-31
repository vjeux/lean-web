// not yet: spidermonkey, javascriptcore
// A constant cannot be assigned, and the standard finds that when it writes the value (§13.15.2, §13.4.2.1): the value is there by then. JavaScriptCore finds it first in the function that declares the constant,
// but not at the top of a script, inside of a `with` or in an `eval`. SpiderMonkey does where it looks for the name when the program runs: inside of a `with`, in an `eval`, and in a function that has one, unless
// the constant is that function's own.
const value = { valueOf() { seen.push('value'); return 1; } };
const seen = [];
for (const code of ['const a = 0; a += value;', '{ const a = 0; a += value; }', 'const a = 0; (() => { a += value; })();', 'const a = 0; with ({}) { a += value; }', 'const a = 0; eval("a += value");',
  'const a = 0; (() => { a += value; eval(""); })();', 'const a = 0; a += value; eval("");', 'const a = value; a++;', 'const a = value; (() => { a++; })();', 'const a = value; with ({}) { a++; }', 'const a = value; eval("--a");']) {
  seen.length = 0;
  try { new Function('value', code)(value); } catch (error) { seen.push(error.name); }
  log(code, ...seen);
}
seen.length = 0;
const top = value;
try { top++; } catch (error) { log('the top of a script', ...seen, error.name); }
/* v8, test262:
"const a = 0; a += value;" "value" "TypeError"
"{ const a = 0; a += value; }" "value" "TypeError"
"const a = 0; (() => { a += value; })();" "value" "TypeError"
"const a = 0; with ({}) { a += value; }" "value" "TypeError"
"const a = 0; eval(\"a += value\");" "value" "TypeError"
"const a = 0; (() => { a += value; eval(\"\"); })();" "value" "TypeError"
"const a = 0; a += value; eval(\"\");" "value" "TypeError"
"const a = value; a++;" "value" "TypeError"
"const a = value; (() => { a++; })();" "value" "TypeError"
"const a = value; with ({}) { a++; }" "value" "TypeError"
"const a = value; eval(\"--a\");" "value" "TypeError"
"the top of a script" "value" "TypeError"
spidermonkey:
"const a = 0; a += value;" "value" "TypeError"
"{ const a = 0; a += value; }" "value" "TypeError"
"const a = 0; (() => { a += value; })();" "value" "TypeError"
"const a = 0; with ({}) { a += value; }" "TypeError"
"const a = 0; eval(\"a += value\");" "TypeError"
"const a = 0; (() => { a += value; eval(\"\"); })();" "TypeError"
"const a = 0; a += value; eval(\"\");" "value" "TypeError"
"const a = value; a++;" "value" "TypeError"
"const a = value; (() => { a++; })();" "value" "TypeError"
"const a = value; with ({}) { a++; }" "TypeError"
"const a = value; eval(\"--a\");" "TypeError"
"the top of a script" "value" "TypeError"
javascriptcore:
"const a = 0; a += value;" "TypeError"
"{ const a = 0; a += value; }" "TypeError"
"const a = 0; (() => { a += value; })();" "value" "TypeError"
"const a = 0; with ({}) { a += value; }" "value" "TypeError"
"const a = 0; eval(\"a += value\");" "value" "TypeError"
"const a = 0; (() => { a += value; eval(\"\"); })();" "value" "TypeError"
"const a = 0; a += value; eval(\"\");" "TypeError"
"const a = value; a++;" "TypeError"
"const a = value; (() => { a++; })();" "value" "TypeError"
"const a = value; with ({}) { a++; }" "value" "TypeError"
"const a = value; eval(\"--a\");" "value" "TypeError"
"the top of a script" "value" "TypeError"
*/
