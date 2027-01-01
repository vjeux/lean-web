// not yet: javascriptcore
// A new RegExp asks what it is made for for its prototype before it converts the pattern and the flags (§22.2.4.1). JavaScriptCore converts them first, and asks for nothing where they are wrong.
const asked = [];
const text = (label, value) => ({ toString() { asked.push(label); return value; } });
const target = new Proxy(function () {}, { get(object, key) { asked.push(key); return object[key]; } });
for (const [pattern, flags] of [['a', 'g'], ['(', 'g'], ['a', 'gg']]) {
  asked.length = 0;
  try { Reflect.construct(RegExp, [text('pattern', pattern), text('flags', flags)], target); } catch (error) { asked.push(error.name); }
  log(...asked);
}
/* v8, spidermonkey, test262:
"prototype" "pattern" "flags"
"prototype" "pattern" "flags" "SyntaxError"
"prototype" "pattern" "flags" "SyntaxError"
javascriptcore:
"pattern" "flags" "prototype"
"pattern" "flags" "SyntaxError"
"pattern" "flags" "SyntaxError"
*/
