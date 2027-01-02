// mode: strict
// not yet: v8
// The elements of a TypedArray are configurable (§10.4.5.2), so one that has elements is not sealed, also when it cannot be extended (§7.3.16). V8 says that it is. It says as the standard whether it is frozen, and
// that one without elements is sealed. One over a buffer that can be resized cannot be made so that it is not extended.
// For the same reason `Object.seal` throws for one that has elements (§7.3.15, §20.1.2.22): none of them can be made so that it is not configurable. V8 throws for one that can be extended, and gives back one that
// cannot, for it takes that one for sealed already.
const says = (label, array) => log(label, Object.isSealed(array), Object.isFrozen(array), Object.isExtensible(array), Object.getOwnPropertyDescriptor(array, 0)?.configurable);
says('two elements', Object.preventExtensions(new Int16Array(2)));
says('one of a buffer', Object.preventExtensions(new Float64Array(new ArrayBuffer(16), 8, 1)));
says('none', Object.preventExtensions(new Int16Array(0)));
says('a property besides', Object.preventExtensions(Object.assign(new Int16Array(2), { a: 1 })));
says('extensible', new Int16Array(2));
says('an array', Object.preventExtensions([1]));
const seals = (label, array) => { try { Object.seal(array); log(label, 'is given back', Object.getOwnPropertyDescriptor(array, 0)?.configurable); } catch (error) { log(label, 'throws', error.name); } };
seals('sealed: two elements', Object.preventExtensions(new Int16Array(2)));
seals('sealed: one of a buffer', Object.preventExtensions(new Float64Array(new ArrayBuffer(16), 8, 1)));
seals('sealed: none', Object.preventExtensions(new Int16Array(0)));
seals('sealed: extensible', new Int16Array(2));
seals('sealed: an array', Object.preventExtensions([1]));
/* v8:
"two elements" true false false true
"one of a buffer" true false false true
"none" true true false undefined
"a property besides" false false false true
"extensible" false false true true
"an array" false false false true
"sealed: two elements" "is given back" true
"sealed: one of a buffer" "is given back" true
"sealed: none" "is given back" undefined
"sealed: extensible" "throws" "TypeError"
"sealed: an array" "is given back" false
spidermonkey, javascriptcore, test262:
"two elements" false false false true
"one of a buffer" false false false true
"none" true true false undefined
"a property besides" false false false true
"extensible" false false true true
"an array" false false false true
"sealed: two elements" "throws" "TypeError"
"sealed: one of a buffer" "throws" "TypeError"
"sealed: none" "is given back" undefined
"sealed: extensible" "throws" "TypeError"
"sealed: an array" "is given back" false
*/
