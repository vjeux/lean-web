// Each essential internal method of two TypedArrays with a property that can't be changed, three times (§6.1.7.3, §10.4.5). The same calls are those of the main algorithms in
// `EcmaEngine.TypedArrayObjectTest`, where a theorem speaks of them. The first one has a fixed length: it is asked as it is, when it can't be extended any more, and when its buffer is detached, which
// happens while an element gets its value. The second one is as long as its buffer, so it can't be made one that can't be extended: it is asked with two elements, with one, and with three.
const prototype = Object.create(null);
const told = (value) => (value === prototype ? 'the prototype' : Array.isArray(value) ? value.join() : value && typeof value === 'object' ? [value.value, value.writable, value.enumerable, value.configurable].join() : String(value));
const keys = (array, method, ...names) => names.map((key) => told(Reflect[method](array, key))).join('; ');
const make = (buffer) => {
  const array = Object.setPrototypeOf(new Uint8Array(buffer), null);
  log(Reflect.defineProperty(array, 'constant', { value: 1, writable: false, enumerable: true, configurable: false }), Reflect.defineProperty(array, 'variable', { value: 1, writable: true, enumerable: true, configurable: false }));
  return array;
};
const askEach = (array) => {
  const define = (key, asked) => Reflect.defineProperty(array, key, asked);
  log([Reflect.isExtensible(array), Reflect.getPrototypeOf(array), Reflect.setPrototypeOf(array, prototype), Reflect.getPrototypeOf(array)].map(told).join('; '));
  log(keys(array, 'getOwnPropertyDescriptor', '0', '1', '2', '-0', 'constant', 'variable', 'missing'));
  log(define('0', { value: 1 }), define('0', { value: 2, configurable: false }), define('1', { enumerable: true, writable: true }), define('2', { value: 1, configurable: true }));
  log(define('constant', { value: 1 }), define('constant', { value: 2 }), keys(array, 'has', '1', '2', 'constant'), keys(array, 'get', '0', '2', 'constant', 'variable'));
  log(['0', '2', 'constant', 'variable'].map((key) => Reflect.set(array, key, 2)).join(), keys(array, 'getOwnPropertyDescriptor', 'variable'));
  log(keys(array, 'deleteProperty', '0', '2', 'constant', 'missing'), told(Reflect.ownKeys(array)), Reflect.preventExtensions(array));
};
const buffer = new ArrayBuffer(2), fixed = make(buffer), other = Object.create(null);
askEach(fixed);
askEach(fixed);
other.valueOf = ArrayBuffer.prototype.transfer.bind(buffer);
other.toString = Reflect.isExtensible.bind(undefined, prototype);
log(Reflect.defineProperty(fixed, '1', { value: other }), buffer.detached);
askEach(fixed);
const changing = new ArrayBuffer(2, { maxByteLength: 4 }), tracking = make(changing), shorter = Object.create(null), longer = Object.create(null);
shorter.valueOf = ArrayBuffer.prototype.resize.bind(changing, 1);
longer.valueOf = ArrayBuffer.prototype.resize.bind(changing, 3);
askEach(tracking);
log(Reflect.set(tracking, '1', shorter), changing.byteLength);
askEach(tracking);
log(Reflect.defineProperty(tracking, '0', { value: longer }), changing.byteLength);
askEach(tracking);
/* all:
true true
"true; null; true; the prototype"
"0,true,true,true; 0,true,true,true; undefined; undefined; 1,false,true,false; 1,true,true,false; undefined"
true false true false
true false "true; false; true" "1; undefined; 1; 1"
"true,true,false,true" "2,true,true,false"
"false; true; false; true" "0,1,constant,variable" true
"false; the prototype; true; the prototype"
"2,true,true,true; 0,true,true,true; undefined; undefined; 1,false,true,false; 2,true,true,false; undefined"
true false true false
true false "true; false; true" "1; undefined; 1; 2"
"true,true,false,true" "2,true,true,false"
"false; true; false; true" "0,1,constant,variable" true
true true
"false; the prototype; true; the prototype"
"undefined; undefined; undefined; undefined; 1,false,true,false; 2,true,true,false; undefined"
false false false false
true false "false; false; true" "undefined; undefined; 1; 2"
"true,true,false,true" "2,true,true,false"
"true; true; false; true" "constant,variable" true
true true
"true; null; true; the prototype"
"0,true,true,true; 0,true,true,true; undefined; undefined; 1,false,true,false; 1,true,true,false; undefined"
true false true false
true false "true; false; true" "1; undefined; 1; 1"
"true,true,false,true" "2,true,true,false"
"false; true; false; true" "0,1,constant,variable" false
true 1
"true; the prototype; true; the prototype"
"2,true,true,true; undefined; undefined; undefined; 1,false,true,false; 2,true,true,false; undefined"
true false false false
true false "false; false; true" "1; undefined; 1; 2"
"true,true,false,true" "2,true,true,false"
"false; true; false; true" "0,constant,variable" false
true 3
"true; the prototype; true; the prototype"
"0,true,true,true; 0,true,true,true; 0,true,true,true; undefined; 1,false,true,false; 2,true,true,false; undefined"
true false true true
true false "true; true; true" "1; 1; 1; 2"
"true,true,false,true" "2,true,true,false"
"false; false; false; true" "0,1,2,constant,variable" false
*/
