// Each essential internal method of a String object with a constant and a property that can be written, before and after it can't be extended any more (§6.1.7.3, §10.4.3). The same calls are those of the
// main algorithm in `EcmaEngine.StringObjectTest`, where a theorem speaks of them.
const object = Object.setPrototypeOf(new String('ab'), null), prototype = Object.create(null);
const told = (value) => (value === prototype ? 'the prototype' : Array.isArray(value) ? value.join() : value && typeof value === 'object' ? [value.value, value.writable, value.enumerable, value.configurable].join() : String(value));
log(Reflect.defineProperty(object, 'constant', { value: 1, writable: false, enumerable: true, configurable: false }));
log(Reflect.defineProperty(object, 'variable', { value: 1, writable: true, enumerable: true, configurable: false }));
for (let round = 0; round < 2; round++) {
  log([Reflect.isExtensible(object), Reflect.getPrototypeOf(object), Reflect.setPrototypeOf(object, prototype), Reflect.getPrototypeOf(object)].map(told).join('; '));
  log(['0', '1', '2', 'constant', 'variable', 'missing'].map((key) => told(Reflect.getOwnPropertyDescriptor(object, key))).join('; '));
  log([{ value: 'a' }, { value: 'c' }].map((asked) => Reflect.defineProperty(object, '0', asked)).join(), Reflect.defineProperty(object, '1', { configurable: true }), Reflect.defineProperty(object, '2', { value: 1, configurable: true }));
  log([{ value: 1 }, { value: 2 }].map((asked) => Reflect.defineProperty(object, 'constant', asked)).join());
  log(['1', 'constant'].map((key) => Reflect.has(object, key)).join(), ['0', 'constant', 'variable'].map((key) => Reflect.get(object, key)).join(), ['0', 'constant', 'variable'].map((key) => Reflect.set(object, key, 2)).join());
  log(told(Reflect.getOwnPropertyDescriptor(object, 'variable')), ['1', '2', 'constant'].map((key) => Reflect.deleteProperty(object, key)).join(), told(Reflect.ownKeys(object)), Reflect.preventExtensions(object));
}
/* all:
true
true
"true; null; true; the prototype"
"a,false,true,false; b,false,true,false; undefined; 1,false,true,false; 1,true,true,false; undefined"
"true,false" false true
"true,false"
"true,true" "a,1,1" "false,false,true"
"2,true,true,false" "false,true,false" "0,1,length,constant,variable" true
"false; the prototype; true; the prototype"
"a,false,true,false; b,false,true,false; undefined; 1,false,true,false; 2,true,true,false; undefined"
"true,false" false false
"true,false"
"true,true" "a,1,2" "false,false,true"
"2,true,true,false" "false,true,false" "0,1,length,constant,variable" true
*/
