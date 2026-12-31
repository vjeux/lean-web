// not yet: javascriptcore
// An assignment evaluates its value, and finds only then that the variable has none yet (§13.15.2, §9.1.1.1.5). JavaScriptCore finds that first, when a function uses the variable and the assignment is a plain `=`.
const seen = [];
const value = () => { seen.push('value'); return 1; };
for (const code of ['a = value(); let a; () => a;', 'a = value(); let a;', '[a] = [value()]; let a; () => a;', 'a += value(); let a; () => a;', 'a ??= value(); let a; () => a;', 'let a; a = value(); () => a;']) {
  seen.length = 0;
  try { new Function('value', `{ ${code} }`)(value); } catch (error) { seen.push(error.name); }
  log(code, ...seen);
}
/* v8, spidermonkey, test262:
"a = value(); let a; () => a;" "value" "ReferenceError"
"a = value(); let a;" "value" "ReferenceError"
"[a] = [value()]; let a; () => a;" "value" "ReferenceError"
"a += value(); let a; () => a;" "ReferenceError"
"a ??= value(); let a; () => a;" "ReferenceError"
"let a; a = value(); () => a;" "value"
javascriptcore:
"a = value(); let a; () => a;" "ReferenceError"
"a = value(); let a;" "value" "ReferenceError"
"[a] = [value()]; let a; () => a;" "value" "ReferenceError"
"a += value(); let a; () => a;" "ReferenceError"
"a ??= value(); let a; () => a;" "ReferenceError"
"let a; a = value(); () => a;" "value"
*/
