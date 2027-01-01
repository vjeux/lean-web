// What a call of an internal method finds out binds those that begin later (§6.1.7.3, "all future calls"). Here a getter of a trap's answer fixes the property and asks the Proxy for it, and then
// the call that came first says that the property can change.
const target = { p: 1 }, said = [];
const ask = () => { const { configurable, writable } = Object.getOwnPropertyDescriptor(asked, 'p'); return [configurable, writable].join(); };
let first = true;
const asked = new Proxy(target, {
  getOwnPropertyDescriptor(object, key) {
    if (!first) return Reflect.getOwnPropertyDescriptor(object, key);
    first = false;
    return { value: 1, writable: true, enumerable: true, get configurable() { Object.freeze(target); said.push('inner ' + ask()); return true; } };
  },
});
said.push('outer ' + ask());
said.push('later ' + ask());
log(said.join('; '));
// The prototype that a Proxy told before its target was fixed doesn't bind it.
const liar = new Proxy({}, { getPrototypeOf: (object) => (Reflect.isExtensible(object) ? null : Reflect.getPrototypeOf(object)) });
log(Reflect.getPrototypeOf(liar) === null, Reflect.preventExtensions(liar), Reflect.setPrototypeOf(liar, Object.prototype), Reflect.setPrototypeOf(liar, null), Reflect.getPrototypeOf(liar) === Object.prototype);
/* all:
"inner false,false; outer true,true; later false,false"
true true true false true
*/
