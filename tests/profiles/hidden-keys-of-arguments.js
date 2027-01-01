// not yet: v8
// `Reflect.ownKeys` has every own property (§10.4.4.6, §10.1.11.1). An element of `arguments` that is made not enumerable is missing in V8 when the function has parameters and no "use strict",
// though the property is there. So it is in `Object.getOwnPropertyNames` and `Object.getOwnPropertyDescriptors`, too.
const keys = (object) => Reflect.ownKeys(object).map(String).filter((key) => key >= '0' && key <= '9').join();
const hide = (object, key) => { Object.defineProperty(object, key, { enumerable: false }); return keys(object); };
log(hide((function (a, b) { return arguments; })(1, 2, 3), '2'), hide((function (a, b) { return arguments; })(1, 2, 3), '1'));
log(hide((function () { return arguments; })(1, 2, 3), '2'), hide((function (a, b) { 'use strict'; return arguments; })(1, 2, 3), '2'), hide([1, 2, 3], '2'));
const own = (function (a) { Object.defineProperty(arguments, '1', { enumerable: false, configurable: false }); return arguments; })(1, 2);
log('1' in own, Reflect.getOwnPropertyDescriptor(own, '1').configurable, Object.getOwnPropertyNames(own).includes('1'), Object.keys(Object.getOwnPropertyDescriptors(own)).includes('1'));
/* v8:
"0,1" "0,2"
"0,1,2" "0,1,2" "0,1,2"
true false false false
spidermonkey, javascriptcore, test262:
"0,1,2" "0,1,2"
"0,1,2" "0,1,2" "0,1,2"
true false true true
*/
