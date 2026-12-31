// mode: strict
// not yet: v8
// The elements of a TypedArray are configurable (§10.4.5.2), so one that has elements is not sealed, also when it cannot be extended (§7.3.16). V8 says that it is. It says as the standard whether it is frozen, and
// that one without elements is sealed. One over a buffer that can be resized cannot be made so that it is not extended.
const says = (label, array) => log(label, Object.isSealed(array), Object.isFrozen(array), Object.isExtensible(array), Object.getOwnPropertyDescriptor(array, 0)?.configurable);
says('two elements', Object.preventExtensions(new Int16Array(2)));
says('one of a buffer', Object.preventExtensions(new Float64Array(new ArrayBuffer(16), 8, 1)));
says('none', Object.preventExtensions(new Int16Array(0)));
says('a property besides', Object.preventExtensions(Object.assign(new Int16Array(2), { a: 1 })));
says('extensible', new Int16Array(2));
says('an array', Object.preventExtensions([1]));
/* v8:
"two elements" true false false true
"one of a buffer" true false false true
"none" true true false undefined
"a property besides" false false false true
"extensible" false false true true
"an array" false false false true
spidermonkey, javascriptcore, test262:
"two elements" false false false true
"one of a buffer" false false false true
"none" true true false undefined
"a property besides" false false false true
"extensible" false false true true
"an array" false false false true
*/
