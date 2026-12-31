// not yet: javascriptcore
// When the default of a name in a pattern throws, the iterator that the pattern takes its values from is closed (§8.6.2). JavaScriptCore leaves it open when a declaration has the pattern and the default is a name
// without a value, and nothing else. It closes it for every other default that throws, also one that has such a name in it, for a name that is nowhere, and where an assignment has the pattern.
const seen = [];
const values = { [Symbol.iterator]() { return this; }, next() { seen.push('next'); return { done: false, value: undefined }; }, return() { seen.push('return'); return {}; } };
for (const code of ['let [q = q] = values;', 'let [q = (q)] = values;', 'let [q = z] = values; let z;', '(function ([q = q]) { })(values);', '(([p = q, q]) => 0)(values);', 'for (const [q = q] of [values]);', 'try { throw values; } catch ([q = q]) { }',
  'let [q = [q]] = values;', 'let [q = (() => q)()] = values;', 'let [q = missing] = values;', 'let [{ a: q = q } = {}] = values;', '[q = q] = values; let q;']) {
  seen.length = 0;
  try { new Function('values', code)(values); } catch (error) { seen.push(error.name); }
  log(code, ...seen);
}
/* v8, spidermonkey, test262:
"let [q = q] = values;" "next" "return" "ReferenceError"
"let [q = (q)] = values;" "next" "return" "ReferenceError"
"let [q = z] = values; let z;" "next" "return" "ReferenceError"
"(function ([q = q]) { })(values);" "next" "return" "ReferenceError"
"(([p = q, q]) => 0)(values);" "next" "return" "ReferenceError"
"for (const [q = q] of [values]);" "next" "return" "ReferenceError"
"try { throw values; } catch ([q = q]) { }" "next" "return" "ReferenceError"
"let [q = [q]] = values;" "next" "return" "ReferenceError"
"let [q = (() => q)()] = values;" "next" "return" "ReferenceError"
"let [q = missing] = values;" "next" "return" "ReferenceError"
"let [{ a: q = q } = {}] = values;" "next" "return" "ReferenceError"
"[q = q] = values; let q;" "next" "return" "ReferenceError"
javascriptcore:
"let [q = q] = values;" "next" "ReferenceError"
"let [q = (q)] = values;" "next" "ReferenceError"
"let [q = z] = values; let z;" "next" "ReferenceError"
"(function ([q = q]) { })(values);" "next" "ReferenceError"
"(([p = q, q]) => 0)(values);" "next" "ReferenceError"
"for (const [q = q] of [values]);" "next" "ReferenceError"
"try { throw values; } catch ([q = q]) { }" "next" "ReferenceError"
"let [q = [q]] = values;" "next" "return" "ReferenceError"
"let [q = (() => q)()] = values;" "next" "return" "ReferenceError"
"let [q = missing] = values;" "next" "return" "ReferenceError"
"let [{ a: q = q } = {}] = values;" "next" "return" "ReferenceError"
"[q = q] = values; let q;" "next" "return" "ReferenceError"
*/
