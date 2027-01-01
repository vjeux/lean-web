// The length of an array makes a Number of the value that it is given, before it looks whether that is the one that it has (§10.4.2.4). So a fixed length takes "3" for 3.
const defines = (object, descriptor) => { try { return Reflect.defineProperty(object, 'length', descriptor); } catch (error) { return error.name; } };
const three = () => Object.freeze([1, 2, 3]);
log(defines(three(), { value: '3' }), defines(three(), { value: { valueOf: () => 3 } }), defines(Object.freeze([1]), { value: true }), defines(Object.freeze([]), { value: null }), defines(Object.freeze([]), { value: -0 }));
log(defines(three(), { value: '4' }), defines(three(), { value: '3', enumerable: true }), defines(three(), { value: '3.5' }), defines(Object.freeze({ length: 3 }), { value: '3' }));
log(defines(new Proxy(three(), {}), { value: '3' }), defines(new Proxy(three(), { defineProperty: () => true }), { value: '3' }), Reflect.set(three(), 'length', '3'));
/* all:
true true true true true
false false "RangeError" false
true "TypeError" false
*/
