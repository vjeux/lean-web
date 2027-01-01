// not yet: v8
// `Object.freeze` makes every own property read-only (§7.3.15). In V8 the length of an array that has no elements, and that could not be extended before, can still be written, though
// `Object.isFrozen` says *true*. It says so of such an array that nobody has frozen, too (§7.3.16).
const ofLength = (array) => {
  const { writable } = Object.getOwnPropertyDescriptor(array, 'length');
  array.length = 5;
  log(writable, array.length, Object.isFrozen(array));
};
ofLength(Object.freeze(Object.preventExtensions([])));
ofLength(Object.freeze(Object.seal(new Array(3))));
ofLength(Object.freeze([]));
ofLength(Object.freeze(Object.preventExtensions([1])));
log(Object.isFrozen(Object.preventExtensions([])), Object.isFrozen(Object.seal([])), Object.isFrozen(Object.seal([1])));
/* v8:
true 5 true
true 5 true
false 0 true
false 1 true
true true false
spidermonkey, javascriptcore, test262:
false 0 true
false 3 true
false 0 true
false 1 true
false false false
*/
