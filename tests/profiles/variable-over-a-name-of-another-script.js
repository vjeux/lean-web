// not yet: javascriptcore
// A script cannot declare a variable that another one has declared with `let`, `const` or `class` (§16.1.7). JavaScriptCore takes it, and the name goes on meaning what it did; it refuses a function.
for (const first of ['let a = 1', 'const a = 1', 'class a {}', 'var a = 1']) {
  for (const second of ['var a = 2', 'function a() {}', 'let a = 3']) {
    const { evalScript } = $262.createRealm();
    evalScript(first);
    let name = 'taken';
    try { evalScript(second); } catch (error) { ({ name } = error); }
    log(first, second, name, evalScript('typeof a'));
  }
}
/* v8, spidermonkey, test262:
"let a = 1" "var a = 2" "SyntaxError" "number"
"let a = 1" "function a() {}" "SyntaxError" "number"
"let a = 1" "let a = 3" "SyntaxError" "number"
"const a = 1" "var a = 2" "SyntaxError" "number"
"const a = 1" "function a() {}" "SyntaxError" "number"
"const a = 1" "let a = 3" "SyntaxError" "number"
"class a {}" "var a = 2" "SyntaxError" "function"
"class a {}" "function a() {}" "SyntaxError" "function"
"class a {}" "let a = 3" "SyntaxError" "function"
"var a = 1" "var a = 2" "taken" "number"
"var a = 1" "function a() {}" "taken" "function"
"var a = 1" "let a = 3" "SyntaxError" "number"
javascriptcore:
"let a = 1" "var a = 2" "taken" "number"
"let a = 1" "function a() {}" "SyntaxError" "number"
"let a = 1" "let a = 3" "SyntaxError" "number"
"const a = 1" "var a = 2" "taken" "number"
"const a = 1" "function a() {}" "SyntaxError" "number"
"const a = 1" "let a = 3" "SyntaxError" "number"
"class a {}" "var a = 2" "taken" "function"
"class a {}" "function a() {}" "SyntaxError" "function"
"class a {}" "let a = 3" "SyntaxError" "function"
"var a = 1" "var a = 2" "taken" "number"
"var a = 1" "function a() {}" "taken" "function"
"var a = 1" "let a = 3" "SyntaxError" "number"
*/
