// not yet: spidermonkey, javascriptcore
// An arguments object is made with its length and its other properties (§10.4.4.6), and its keys are in the order of their making, strings before symbols (§10.1.11.1). SpiderMonkey makes them when somebody asks for
// all of them, so one that a program adds before that comes first. JavaScriptCore has an added one behind the symbol, and where the object is not mapped to the parameters (in strict code, or with a default among
// them) in front of `callee`.
const keys = (object) => log(Reflect.ownKeys(object).map(String).join(' '));
(function () { keys(arguments); })();
(function () { arguments.added = 1; keys(arguments); })();
(function () { 'use strict'; arguments.added = 1; keys(arguments); })();
(function (a = 1) { arguments.added = 1; keys(arguments); })();
(function () { arguments[Symbol('added')] = 1; keys(arguments); })();
(function () { Reflect.ownKeys(arguments); arguments.added = 1; keys(arguments); })();
(function () { Object.preventExtensions(arguments); keys(arguments); })();
/* v8, test262:
"length callee Symbol(Symbol.iterator)"
"length callee added Symbol(Symbol.iterator)"
"length callee added Symbol(Symbol.iterator)"
"length callee added Symbol(Symbol.iterator)"
"length callee Symbol(Symbol.iterator) Symbol(added)"
"length callee added Symbol(Symbol.iterator)"
"length callee Symbol(Symbol.iterator)"
spidermonkey:
"length callee Symbol(Symbol.iterator)"
"added length callee Symbol(Symbol.iterator)"
"added length callee Symbol(Symbol.iterator)"
"added length callee Symbol(Symbol.iterator)"
"length callee Symbol(added) Symbol(Symbol.iterator)"
"length callee added Symbol(Symbol.iterator)"
"length callee Symbol(Symbol.iterator)"
javascriptcore:
"length callee Symbol(Symbol.iterator)"
"length callee Symbol(Symbol.iterator) added"
"length added callee Symbol(Symbol.iterator)"
"length added callee Symbol(Symbol.iterator)"
"length callee Symbol(Symbol.iterator) Symbol(added)"
"length callee Symbol(Symbol.iterator) added"
"length callee Symbol(Symbol.iterator)"
*/
