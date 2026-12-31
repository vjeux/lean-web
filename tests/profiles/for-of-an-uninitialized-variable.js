// not yet: javascriptcore
// An assignment to a variable that has no value yet throws. A `for-of` closes its iterator then (§14.7.5.7), and a `for-in` ends. JavaScriptCore goes on in both. It throws when the
// variable stands in a pattern, and when the assignment is one of its own.
const seen = [];
const values = { [Symbol.iterator]() { return this; }, next() { seen.push('next'); return { done: seen.length > 3, value: [1] }; }, return() { seen.push('return'); return {}; } };
for (const code of ['for (a of values);', 'for (a in { b: 1, c: 2 }) seen.push("turn");', 'for ([a] of values);', 'for (const b of values) a = b;']) {
  seen.length = 0;
  try { new Function('values', 'seen', `{ ${code} let a; }`)(values, seen); } catch (error) { seen.push(error.name); }
  log(code, ...seen);
}
/* v8, spidermonkey, test262:
"for (a of values);" "next" "return" "ReferenceError"
"for (a in { b: 1, c: 2 }) seen.push(\"turn\");" "ReferenceError"
"for ([a] of values);" "next" "return" "ReferenceError"
"for (const b of values) a = b;" "next" "return" "ReferenceError"
javascriptcore:
"for (a of values);" "next" "next" "next" "next"
"for (a in { b: 1, c: 2 }) seen.push(\"turn\");" "turn" "turn"
"for ([a] of values);" "next" "return" "ReferenceError"
"for (const b of values) a = b;" "next" "return" "ReferenceError"
*/
