// not yet: javascriptcore
// `super.a = value` asks for *this* before it evaluates the value, or the key (§13.15.2, §13.3.7.1), and before `super()` has returned there is none: a ReferenceError. JavaScriptCore evaluates both first.
const seen = [];
const step = (name) => { seen.push(name); return name; };
for (const code of ['super.a = step("value")', 'super[step("key")] = step("value")', 'super.a = null.b', 'super[step("key")]', 'super.a += step("value")', 'this.a = step("value")']) {
  seen.length = 0;
  try { new (new Function('step', `return class extends Object { constructor() { ${code}; super(); } }`)(step))(); } catch (error) { log(code, ...seen, error.name); }
}
/* v8, spidermonkey, test262:
"super.a = step(\"value\")" "ReferenceError"
"super[step(\"key\")] = step(\"value\")" "ReferenceError"
"super.a = null.b" "ReferenceError"
"super[step(\"key\")]" "ReferenceError"
"super.a += step(\"value\")" "ReferenceError"
"this.a = step(\"value\")" "ReferenceError"
javascriptcore:
"super.a = step(\"value\")" "value" "ReferenceError"
"super[step(\"key\")] = step(\"value\")" "key" "value" "ReferenceError"
"super.a = null.b" "TypeError"
"super[step(\"key\")]" "ReferenceError"
"super.a += step(\"value\")" "ReferenceError"
"this.a = step(\"value\")" "ReferenceError"
*/
