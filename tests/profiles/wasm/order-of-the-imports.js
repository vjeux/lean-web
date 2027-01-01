// not yet: v8, spidermonkey, javascriptcore
// A module with several imports: each is read and converted in its turn (WebAssembly JavaScript Interface §5, “read the imports”), and only when all of them are there the core compares them with their types (§5, “instantiate the
// core of a WebAssembly module”, step 2). So what is wrong with the second one comes before a wrong type of the first.
const { Global, Instance, Memory, Module, Tag } = WebAssembly;
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const section = (id, ...items) => [id, items.flat().length + 1, items.length, ...items.flat()];
const bytesOf = (...sections) => Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...sections.flat());
const types = { func: [0, 0], i32: [3, 0x7f, 0], memory: [2, 0, 1], tag: [4, 0, 1] };
const order = (first, second, imports) => {
  const seen = [];
  const noticed = (name, object) => new Proxy(object, { get(target, key) { seen.push(name + key); return Object.getPrototypeOf(target[key] ?? 1) === Object.prototype ? noticed(`${key}.`, target[key]) : target[key]; } });
  const module = new Module(bytesOf(section(1, [0x60, 0, 0], [0x60, 1, 0x7f, 0]), section(2, [...text("a"), ...text("w"), ...types[first]], [...text("b"), ...text("x"), ...types[second]])));
  try { new Instance(module, noticed("", imports)); } catch (error) { seen.push(error.name); }
  return seen.join(", ");
};
// The first one is nothing that the import can be, and the second has no module.
log(order("func", "i32", { a: { w: 1 } }));
log(order("i32", "i32", { a: { w: "no number" } }));
// The first one can be one by its class, and has another type.
log(order("tag", "i32", { a: { w: new Tag({ parameters: [] }) } }));
log(order("memory", "i32", { a: { w: new Memory({ initial: 0 }) } }));
log(order("i32", "func", { a: { w: new Global({ value: "i64" }) } }));
log(order("tag", "func", { a: { w: new Tag({ parameters: [] }) }, b: { x: 1 } }));
/* v8:
"a, a.w, b, TypeError"
"a, a.w, b, TypeError"
"a, a.w, b, TypeError"
"a, a.w, b, TypeError"
"a, a.w, b, TypeError"
"a, a.w, b, b.x, LinkError"
spidermonkey:
"a, a.w, LinkError"
"a, a.w, LinkError"
"a, a.w, LinkError"
"a, a.w, b, TypeError"
"a, a.w, LinkError"
"a, a.w, LinkError"
javascriptcore:
"a, a.w, LinkError"
"a, a.w, LinkError"
"a, a.w, LinkError"
"a, a.w, LinkError"
"a, a.w, LinkError"
"a, a.w, LinkError"
test262:
throws ReferenceError
*/
