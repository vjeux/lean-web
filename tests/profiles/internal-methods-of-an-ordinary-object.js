// Each essential internal method of an ordinary object with a constant and a property that can be written, before and after it can't be extended any more (§6.1.7.3, §10.1). The same calls are those of the
// main algorithm in `EcmaEngine.OrdinaryTest`, where a theorem speaks of them.
const object = Object.create(null), prototype = Object.create(null);
const told = (value) => (value === prototype ? 'the prototype' : Array.isArray(value) ? value.join() : value && typeof value === 'object' ? [value.value, value.writable, value.enumerable, value.configurable].join() : String(value));
log(Reflect.defineProperty(object, 'constant', { value: 1, writable: false, enumerable: true, configurable: false }));
log(Reflect.defineProperty(object, 'variable', { value: 1, writable: true, enumerable: true, configurable: false }));
for (let round = 0; round < 2; round++) {
  log([Reflect.isExtensible(object), Reflect.getPrototypeOf(object), Reflect.setPrototypeOf(object, prototype), Reflect.getPrototypeOf(object)].map(told).join('; '));
  log(['constant', 'variable', 'missing'].map((key) => told(Reflect.getOwnPropertyDescriptor(object, key))).join('; '));
  log([{ value: 1 }, { value: 2 }].map((asked) => Reflect.defineProperty(object, 'constant', asked)).join(), Reflect.defineProperty(object, 'missing', { value: 1, configurable: true }));
  log(Reflect.has(object, 'constant'), Reflect.get(object, 'constant'), Reflect.get(object, 'variable'), Reflect.set(object, 'constant', 2), Reflect.set(object, 'variable', 2));
  log(told(Reflect.getOwnPropertyDescriptor(object, 'variable')), Reflect.deleteProperty(object, 'constant'), Reflect.deleteProperty(object, 'missing'), told(Reflect.ownKeys(object)), Reflect.preventExtensions(object));
}
/* all:
true
true
"true; null; true; the prototype"
"1,false,true,false; 1,true,true,false; undefined"
"true,false" true
true 1 1 false true
"2,true,true,false" false true "constant,variable" true
"false; the prototype; true; the prototype"
"1,false,true,false; 2,true,true,false; undefined"
"true,false" false
true 1 2 false true
"2,true,true,false" false true "constant,variable" true
*/
