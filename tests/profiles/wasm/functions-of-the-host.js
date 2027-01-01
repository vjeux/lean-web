// not yet: v8, spidermonkey, javascriptcore
// A function of JavaScript that a module imports and exports again is an Exported Function (WebAssembly JavaScript Interface §5.6): its arguments are converted to the parameters and the result to the result, both ways, and a module
// that imports it gets the function that it is, not a new one.
// (module (import "a" "f" (func (param i32) (result i32))) (export "f" (func 0)))
const { Instance, Module } = WebAssembly;
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const section = (id, ...items) => [id, items.flat().length + 1, items.length, ...items.flat()];
const bytesOf = (...sections) => Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...sections.flat());
const again = (f) => new Instance(new Module(bytesOf(section(1, [0x60, 1, 0x7f, 1, 0x7f]), section(2, [...text("a"), ...text("f"), 0, 0]), section(7, [...text("f"), 0, 0]))), { a: { f } }).exports.f;
const f = again((...given) => { log(given); return "7"; });
log(f("3", 4));
log(f());
try { log(f(1n)); } catch (error) { log(error.name); }
log(again(f) === f);
/* v8, spidermonkey:
array{ 0: 3 length-e-c: 1 }
7
array{ 0: 0 length-e-c: 1 }
7
"TypeError"
true
javascriptcore:
array{ 0: "3" 1: 4 length-e-c: 2 }
"7"
array{ length-e-c: 0 }
"7"
array{ 0: 1n length-e-c: 1 }
"7"
false
test262:
throws ReferenceError
*/
