// Each essential internal method of an array with an element and a property that can't be changed, before and after it can't be extended any more (§6.1.7.3, §10.4.2). The same calls are those of the main
// algorithm in `EcmaEngine.ArrayObjectTest`, where a theorem speaks of them. In the first round the value for `length` is an object once whose `valueOf` makes the `length` of the same array a constant.
const array = Object.setPrototypeOf([], null), prototype = Object.create(null);
const told = (value) => (value === prototype ? 'the prototype' : Array.isArray(value) ? value.join() : value && typeof value === 'object' ? [value.value, value.writable, value.enumerable, value.configurable].join() : String(value));
const define = (key, asked) => Reflect.defineProperty(array, key, asked);
log(define('0', { value: 1, writable: false, enumerable: true, configurable: false }), define('1', { value: 1, writable: true, enumerable: true, configurable: true }));
log(define('constant', { value: 1, writable: false, enumerable: true, configurable: false }), define('variable', { value: 1, writable: true, enumerable: true, configurable: false }));
const constant = Object.create(null), other = Object.create(null);
constant.writable = false;
other.valueOf = Reflect.defineProperty.bind(undefined, array, 'length', constant);
for (let round = 0; round < 2; round++) {
  log([Reflect.isExtensible(array), Reflect.getPrototypeOf(array), Reflect.setPrototypeOf(array, prototype), Reflect.getPrototypeOf(array)].map(told).join('; '));
  log(['length', '0', '1', 'constant', 'missing'].map((key) => told(Reflect.getOwnPropertyDescriptor(array, key))).join('; '));
  log([{ value: 1 }, { value: 0 }, {}, { value: other }, { value: '1' }, { value: 2 }, { value: 1, enumerable: true }].map((asked) => define('length', asked)).join(), told(Reflect.getOwnPropertyDescriptor(array, 'length')));
  log(define('1', { value: 1 }), [{ value: 1 }, { value: 2 }].map((asked) => define('0', asked)).join(), [{ value: 1 }, { value: 2 }].map((asked) => define('constant', asked)).join());
  log(['length', '1'].map((key) => Reflect.has(array, key)).join(), ['0', 'length'].map((key) => Reflect.get(array, key)).join(), ['0', 'length', 'variable'].map((key) => Reflect.set(array, key, 2)).join());
  log(['0', 'length', 'missing'].map((key) => Reflect.deleteProperty(array, key)).join(), told(Reflect.ownKeys(array)), Reflect.preventExtensions(array));
}
/* all:
true true
true true
"true; null; true; the prototype"
"2,true,false,false; 1,false,true,false; 1,true,true,true; 1,false,true,false; undefined"
"true,false,true,true,true,false,false" "1,false,false,false"
false "true,false" "true,false"
"true,false" "1,1" "false,false,true"
"false,false,true" "0,length,constant,variable" true
"false; the prototype; true; the prototype"
"1,false,false,false; 1,false,true,false; undefined; 1,false,true,false; undefined"
"true,false,true,true,true,false,false" "1,false,false,false"
false "true,false" "true,false"
"true,false" "1,1" "false,false,true"
"false,false,true" "0,length,constant,variable" true
*/
