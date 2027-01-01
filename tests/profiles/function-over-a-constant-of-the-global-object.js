// not yet: v8
// A script cannot declare a function where the global object has a property that can neither be configured nor written, as `undefined` and `NaN`, and that is a TypeError (§16.1.7). V8 throws a SyntaxError in a
// script, and the TypeError in `eval` (§19.2.1.3). A variable can have the name.
const { evalScript } = $262.createRealm();
for (const text of ['function undefined() {}', 'function NaN() {}', '(0, eval)("function undefined() {}")', 'var undefined', 'let undefined']) {
  try { evalScript(text); log(text); } catch (error) { log(text, error.name); }
}
/* v8:
"function undefined() {}" "SyntaxError"
"function NaN() {}" "SyntaxError"
"(0, eval)(\"function undefined() {}\")" "TypeError"
"var undefined"
"let undefined" "SyntaxError"
spidermonkey, javascriptcore, test262:
"function undefined() {}" "TypeError"
"function NaN() {}" "TypeError"
"(0, eval)(\"function undefined() {}\")" "TypeError"
"var undefined"
"let undefined" "SyntaxError"
*/
