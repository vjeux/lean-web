// not yet: javascriptcore
// `'a' + symbol` throws before the next summand is evaluated (§13.8.1.1, §13.15.3), for a sum goes from left to right. JavaScriptCore evaluates all summands of a sum when its first or its second is a string literal
// or a `typeof`, also with parentheses around the first two, and then throws; not for a template, and not for the first three when the literal stands behind them.
const seen = [];
const say = () => { seen.push('evaluated'); return 1; };
const a = 'a';
for (const code of ["'a' + Symbol() + say()", "1 + 'a' + Symbol() + say()", "('a' + 1) + Symbol() + say()", 'typeof 1 + Symbol() + say()', "'a' + { toString() { throw null; } } + say()", 'a + Symbol() + say()', '1 + Symbol() + say()', '`a` + Symbol() + say()',
  "'a' + (1 + Symbol()) + say()", "1 + 2 + Symbol() + 'a' + say()"]) {
  seen.length = 0;
  try { eval(code); } catch (error) { seen.push(error?.name); }
  log(code, ...seen);
}
/* v8, spidermonkey, test262:
"'a' + Symbol() + say()" "TypeError"
"1 + 'a' + Symbol() + say()" "TypeError"
"('a' + 1) + Symbol() + say()" "TypeError"
"typeof 1 + Symbol() + say()" "TypeError"
"'a' + { toString() { throw null; } } + say()" undefined
"a + Symbol() + say()" "TypeError"
"1 + Symbol() + say()" "TypeError"
"`a` + Symbol() + say()" "TypeError"
"'a' + (1 + Symbol()) + say()" "TypeError"
"1 + 2 + Symbol() + 'a' + say()" "TypeError"
javascriptcore:
"'a' + Symbol() + say()" "evaluated" "TypeError"
"1 + 'a' + Symbol() + say()" "evaluated" "TypeError"
"('a' + 1) + Symbol() + say()" "evaluated" "TypeError"
"typeof 1 + Symbol() + say()" "evaluated" "TypeError"
"'a' + { toString() { throw null; } } + say()" undefined
"a + Symbol() + say()" "TypeError"
"1 + Symbol() + say()" "TypeError"
"`a` + Symbol() + say()" "TypeError"
"'a' + (1 + Symbol()) + say()" "TypeError"
"1 + 2 + Symbol() + 'a' + say()" "TypeError"
*/
