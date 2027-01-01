// What a test of the JavaScript API finds before `testharness.js` runs. `end.js` has what is left of it afterwards: `results()` is the answer of the suite, and `shown` is how `lean-web-idl` asks for what an expression gives.
var self = globalThis;
// A shell need not have a console, and some tests write to it.
var console = self.console || { log() {} };
var shown = (value) => JSON.stringify(value);
