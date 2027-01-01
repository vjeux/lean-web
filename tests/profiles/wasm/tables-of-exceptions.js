// not yet: v8, spidermonkey, javascriptcore
// Tables whose elements are references to exceptions, for which JavaScript has no value (WebAssembly JavaScript Interface §5.4, docs/spec-issues/wasm-js-exnref-imports.md): `get` and `set` are a TypeError, and `grow` is one when
// it has a value, and adds *null* without one.
// (module (table (export "a") 1 exnref) (table (export "b") 1 (ref null noexn)))
const { Instance, Module } = WebAssembly;
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const section = (id, ...items) => [id, items.flat().length + 1, items.length, ...items.flat()];
const bytesOf = (...sections) => Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...sections.flat());
const gives = (f) => { try { return f(); } catch (error) { return error.name; } };
for (const name of ["a", "b"]) {
  const table = new Instance(new Module(bytesOf(section(4, [0x69, 0, 1], [0x74, 0, 1]), section(7, [...text("a"), 1, 0], [...text("b"), 1, 1])))).exports[name];
  log(gives(() => table.get(0)), gives(() => table.set(0)), gives(() => table.set(0, null)), gives(() => table.set(0, undefined)));
  log(gives(() => table.grow(1)), gives(() => table.grow(1, null)), gives(() => table.grow(1, undefined)), gives(() => table.grow(1, 5)));
}
/* v8:
"TypeError" undefined "TypeError" "TypeError"
1 "TypeError" "TypeError" "TypeError"
"TypeError" undefined "TypeError" "TypeError"
1 "TypeError" "TypeError" "TypeError"
spidermonkey:
"TypeError" "TypeError" "TypeError" "TypeError"
"TypeError" "TypeError" "TypeError" "TypeError"
"TypeError" undefined undefined "TypeError"
1 2 "TypeError" "TypeError"
javascriptcore:
"TypeError" "TypeError" "TypeError" "TypeError"
1 2 "TypeError" "TypeError"
null undefined undefined "TypeError"
1 2 "TypeError" "TypeError"
test262:
throws ReferenceError
*/
