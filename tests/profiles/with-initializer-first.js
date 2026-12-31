// not yet: v8, javascriptcore
// What an assignment or an initializer writes to is resolved before the value is evaluated (§13.15.2, §14.3.2.1), and a name in a pattern before its default (§13.15.5.3, §13.15.5.5, §13.15.5.6, §8.6.3, §14.3.3.3). In a `with`, V8
// looks up what the value names first, in all of these, and JavaScriptCore in a default. What the pattern takes its values from, a key in it, and what a `for-of` goes over are evaluated before everywhere, and a `let`
// looks nothing up.
const seen = [];
const object = new Proxy({}, { has(target, key) { seen.push(key); return false; } });
for (const code of ['with (object) { var x = y; }', 'with (object) { x = y; } var x;', 'with (object) { for (var x = y; ;) break; }', 'with (object) { [x = y] = []; } var x;', 'with (object) { ({ x = y } = {}); } var x;',
  'with (object) { ({ a: x = y } = {}); } var x;', 'with (object) { var [x = y] = []; }', 'with (object) { var { a: x = y } = {}; }', 'with (object) { for ([x = y] of [[]]); } var x;', 'with (object) { var { x } = y; }',
  'with (object) { ({ [y]: x } = {}); } var x;', 'with (object) { for (var x of y); }', 'with (object) { let x = y; }', 'with (object) { let [x = y] = []; }']) {
  seen.length = 0;
  new Function('object', 'y', code)(object, []);
  log(code, ...seen);
}
/* v8:
"with (object) { var x = y; }" "y" "x"
"with (object) { x = y; } var x;" "y" "x"
"with (object) { for (var x = y; ;) break; }" "y" "x"
"with (object) { [x = y] = []; } var x;" "y" "x"
"with (object) { ({ x = y } = {}); } var x;" "y" "x"
"with (object) { ({ a: x = y } = {}); } var x;" "y" "x"
"with (object) { var [x = y] = []; }" "y" "x"
"with (object) { var { a: x = y } = {}; }" "y" "x"
"with (object) { for ([x = y] of [[]]); } var x;" "y" "x"
"with (object) { var { x } = y; }" "y" "x"
"with (object) { ({ [y]: x } = {}); } var x;" "y" "x"
"with (object) { for (var x of y); }" "y"
"with (object) { let x = y; }" "y"
"with (object) { let [x = y] = []; }" "y"
spidermonkey, test262:
"with (object) { var x = y; }" "x" "y"
"with (object) { x = y; } var x;" "x" "y"
"with (object) { for (var x = y; ;) break; }" "x" "y"
"with (object) { [x = y] = []; } var x;" "x" "y"
"with (object) { ({ x = y } = {}); } var x;" "x" "y"
"with (object) { ({ a: x = y } = {}); } var x;" "x" "y"
"with (object) { var [x = y] = []; }" "x" "y"
"with (object) { var { a: x = y } = {}; }" "x" "y"
"with (object) { for ([x = y] of [[]]); } var x;" "x" "y"
"with (object) { var { x } = y; }" "y" "x"
"with (object) { ({ [y]: x } = {}); } var x;" "y" "x"
"with (object) { for (var x of y); }" "y"
"with (object) { let x = y; }" "y"
"with (object) { let [x = y] = []; }" "y"
javascriptcore:
"with (object) { var x = y; }" "x" "y"
"with (object) { x = y; } var x;" "x" "y"
"with (object) { for (var x = y; ;) break; }" "x" "y"
"with (object) { [x = y] = []; } var x;" "y" "x"
"with (object) { ({ x = y } = {}); } var x;" "y" "x"
"with (object) { ({ a: x = y } = {}); } var x;" "y" "x"
"with (object) { var [x = y] = []; }" "y" "x"
"with (object) { var { a: x = y } = {}; }" "y" "x"
"with (object) { for ([x = y] of [[]]); } var x;" "y" "x"
"with (object) { var { x } = y; }" "y" "x"
"with (object) { ({ [y]: x } = {}); } var x;" "y" "x"
"with (object) { for (var x of y); }" "y"
"with (object) { let x = y; }" "y"
"with (object) { let [x = y] = []; }" "y"
*/
