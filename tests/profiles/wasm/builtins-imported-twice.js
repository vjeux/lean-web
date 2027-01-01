// not yet: v8, spidermonkey, javascriptcore
// A builtin that a module imports twice is one function (WebAssembly JavaScript Interface §5, “read the imports”: a set of builtins is instantiated once for an instance, §6, and the same address has the same Exported Function, §5.6).
// (module (import "wasm:js-string" "length" …) (import "wasm:js-string" "length" …) and both exported)
const { Instance, Module } = WebAssembly;
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const section = (id, ...items) => [id, items.flat().length + 1, items.length, ...items.flat()];
const bytesOf = (...sections) => Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...sections.flat());
const one = [...text("wasm:js-string"), ...text("length"), 0, 0];
const module = new Module(bytesOf(section(1, [0x60, 1, 0x6f, 1, 0x7f]), section(2, one, one), section(7, [...text("a"), 0, 0], [...text("b"), 0, 1])), { builtins: ["js-string"] });
const first = new Instance(module, {}).exports, second = new Instance(module, {}).exports;
log(first.a === first.b, first.a === second.a);
/* v8, javascriptcore:
false false
spidermonkey:
true false
test262:
throws ReferenceError
*/
