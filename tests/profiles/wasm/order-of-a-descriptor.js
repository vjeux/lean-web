// not yet: v8, spidermonkey, javascriptcore
// When the constructors of `Memory` and `Table` read the members of a descriptor and convert them: each number before the next member is read, and the `element` of a table first, as the specification's own tests have it
// (docs/spec-issues/wasm-js-order-of-a-descriptor.md). The prototype of the new object comes when all of them are read (Web IDL §3.7.1).
const order = (Class, members) => {
  const seen = [];
  const target = new Proxy(function () {}, { get(object, key) { seen.push(key); return object[key]; } });
  const descriptor = {};
  for (const [key, value] of Object.entries(members)) Object.defineProperty(descriptor, key, { get() { seen.push(key); return typeof value === "string" ? value : { valueOf() { seen.push(`${key} as a number`); return value; } }; } });
  try { Reflect.construct(Class, [descriptor], target); } catch (error) { seen.push(error.name); }
  return seen.join(", ");
};
log(order(WebAssembly.Memory, { address: "i32", initial: 1, maximum: 2 }));
log(order(WebAssembly.Memory, { initial: -1, maximum: 2 }));
log(order(WebAssembly.Memory, { initial: 65537, maximum: 65538 }));
log(order(WebAssembly.Table, { address: "i32", element: "externref", initial: 1, maximum: 2 }));
/* v8:
"prototype, address, initial, initial as a number, maximum, maximum as a number"
"prototype, initial, initial as a number, TypeError"
"prototype, initial, initial as a number, RangeError"
"prototype, element, address, initial, initial as a number, maximum, maximum as a number"
spidermonkey:
"address, initial, initial as a number, maximum, maximum as a number, prototype"
"initial, initial as a number, TypeError"
"initial, initial as a number, maximum, maximum as a number, RangeError"
"element, address, initial, initial as a number, maximum, maximum as a number, prototype"
javascriptcore:
"prototype, address, initial, initial as a number, maximum, maximum as a number"
"prototype, initial, initial as a number, TypeError"
"prototype, initial, initial as a number, RangeError"
"prototype, address, element, initial, initial as a number, maximum, maximum as a number"
test262:
throws ReferenceError
*/
