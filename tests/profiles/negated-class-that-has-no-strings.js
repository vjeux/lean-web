// not yet: javascriptcore
// A class with `^` cannot contain strings, and whether it may contain some is a question about its text (§22.2.1.1, §22.2.1.8): an intersection does when both of its sides do, a difference when its first side does.
// JavaScriptCore refuses an intersection also when only its first side has a string.
for (const text of ['[^\\q{ab}&&a]', '[^a&&\\q{ab}]', '[^[\\q{ab}]&&a&&b]', '[^a&&b&&\\q{ab}]', '[^\\q{ab}&&\\q{ab}]', '[^\\q{ab}--\\q{ab}]', '[^a--\\q{ab}]', '[^\\q{a}]', '[^\\q{ab}]']) {
  try { log(text, [...'ab'].map((c) => new RegExp(text, 'v').test(c))); } catch (error) { log(text, error.name); }
}
/* v8, spidermonkey, test262:
"[^\\q{ab}&&a]" array{ 0: true 1: true length-e-c: 2 }
"[^a&&\\q{ab}]" array{ 0: true 1: true length-e-c: 2 }
"[^[\\q{ab}]&&a&&b]" array{ 0: true 1: true length-e-c: 2 }
"[^a&&b&&\\q{ab}]" array{ 0: true 1: true length-e-c: 2 }
"[^\\q{ab}&&\\q{ab}]" "SyntaxError"
"[^\\q{ab}--\\q{ab}]" "SyntaxError"
"[^a--\\q{ab}]" array{ 0: false 1: true length-e-c: 2 }
"[^\\q{a}]" array{ 0: false 1: true length-e-c: 2 }
"[^\\q{ab}]" "SyntaxError"
javascriptcore:
"[^\\q{ab}&&a]" "SyntaxError"
"[^a&&\\q{ab}]" array{ 0: true 1: true length-e-c: 2 }
"[^[\\q{ab}]&&a&&b]" "SyntaxError"
"[^a&&b&&\\q{ab}]" array{ 0: true 1: true length-e-c: 2 }
"[^\\q{ab}&&\\q{ab}]" "SyntaxError"
"[^\\q{ab}--\\q{ab}]" "SyntaxError"
"[^a--\\q{ab}]" array{ 0: false 1: true length-e-c: 2 }
"[^\\q{a}]" array{ 0: false 1: true length-e-c: 2 }
"[^\\q{ab}]" "SyntaxError"
*/
