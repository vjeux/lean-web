// not yet: v8, spidermonkey, javascriptcore
// Which errors of JavaScript WebAssembly can't catch (docs/spec-issues/wasm-js-traps-through-javascript.md): that of a trap and that of a full stack, wherever a function that a module imports throws them. What WebAssembly throws itself it can
// catch, whatever object it is, and so it can the error of too many arguments for a call, of which the texts say nothing.
// (module (import "m" "f" (func)) (import "m" "js" (tag (param externref))) (func (export "trap") unreachable) (func (export "all") (result i32) (block (try_table (catch_all 0) (call 0) (return (i32.const 0)))) (i32.const 1))
//   (func (export "throws") (param externref) (result i32) (block (try_table (catch_all 0) (throw 0 (local.get 0)))) (i32.const 1)))
const { Instance, JSTag, Module } = WebAssembly;
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const section = (id, ...items) => [id, items.flat().length + 1, items.length, ...items.flat()];
const code = (...bytes) => [bytes.length + 2, 0, ...bytes, 0x0b];
const module = new Module(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...section(1, [0x60, 0, 0], [0x60, 0, 1, 0x7f], [0x60, 1, 0x6f, 0], [0x60, 1, 0x6f, 1, 0x7f]), ...section(2, [...text("m"), ...text("f"), 0, 0], [...text("m"), ...text("js"), 4, 0, 2]),
  ...section(3, [0], [1], [3]), ...section(7, [...text("trap"), 0, 1], [...text("all"), 0, 2], [...text("throws"), 0, 3]),
  ...section(10, code(0), code(2, 0x40, 0x1f, 0x40, 1, 2, 0, 0x10, 0, 0x41, 0, 0x0f, 0x0b, 0x0b, 0x41, 1), code(2, 0x40, 0x1f, 0x40, 1, 2, 0, 0x20, 0, 8, 0, 0x0b, 0x0b, 0x41, 1))));
const made = (f) => new Instance(module, { m: { f, js: JSTag } }).exports;
const result = (f) => { try { return f() === 1 ? "caught" : "not thrown"; } catch (error) { return "not caught"; } };
const thrown = (f) => { try { f(); } catch (error) { return error; } };
const fills = () => fills();
const trap = thrown(() => made(fills).trap()), full = thrown(fills);
log(result(() => made(() => made(fills).trap()).all()), result(() => made(() => { throw trap; }).all()), result(() => made(() => { throw new WebAssembly.RuntimeError(); }).all()));
log(result(() => made(fills).all()), result(() => made(() => { throw full; }).all()));
log(result(() => made(fills).throws(trap)), result(() => made(fills).throws(full)), result(() => made(fills).throws(1)));
log(result(() => made(() => { (() => {}).apply(null, { length: 10000000 }); }).all()));
/* v8:
"not caught" "not caught" "caught"
"not caught" "not caught"
"not caught" "not caught" "caught"
"not caught"
spidermonkey:
"not caught" "not caught" "caught"
"not caught" "caught"
"caught" "caught" "caught"
"caught"
javascriptcore:
"not caught" "not caught" "caught"
"not caught" "not caught"
"caught" "caught" "caught"
"not caught"
test262:
throws ReferenceError
*/
