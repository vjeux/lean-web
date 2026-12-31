// parse
// not yet: v8, javascriptcore
// Two departures in one text: V8 takes no parameter of `catch` with the name `let` inside of a pattern (let-in-a-pattern-of-catch), and JavaScriptCore no `{ l\u0065t }` in a pattern
// (escaped-word-in-a-pattern).
// also: try{}catch({l\u0065t=a}){}
// also: try{}catch([{l\u0065t}]){}
// also: try{}catch({a:{l\u0065t}}){}
// beside: try{}catch({a}){}
// beside: try{}catch(l\u0065t){}
// beside: function a({b}){}
try{}catch({l\u0065t}){}
/* v8, javascriptcore:
is no program
spidermonkey, test262:
is a program
*/
