// not yet: v8, spidermonkey, javascriptcore
// What the options of the compiler can be (WebAssembly JavaScript Interface §5): `builtins` is a sequence of Strings, so an object with an iterator, whose values are converted to Strings (Web IDL §3.2.21); a String instead of it is
// taken, and names nothing (docs/spec-issues/wasm-js-builtins-in-a-string.md). `importedStringConstants` is converted to a String, unless it is *null* or *undefined*.
const { Module, validate } = WebAssembly;
const text = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const section = (id, ...items) => [id, items.flat().length + 1, items.length, ...items.flat()];
const bytesOf = (...sections) => Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...sections.flat());
// Its import has the name of a builtin and another type, so it is valid only when the builtins are not on.
const other = bytesOf(section(1, [0x60, 1, 0x6f, 1, 0x6f]), section(2, [...text("wasm:js-string"), ...text("length"), 0, 0]));
const builtins = (value) => { try { return validate(other, { builtins: value }) ? "off" : "on"; } catch (error) { return error.name; } };
log(builtins(["js-string"]), builtins(new Set(["js-string"])), builtins({ length: 1, 0: "js-string" }), builtins([{ toString: () => "js-string" }]));
log(builtins("js-string"), builtins(null), builtins(1), builtins({}), builtins([1]), builtins([Symbol()]));
// A module that imports the String `x` from `s`.
const strings = bytesOf(section(2, [...text("s"), ...text("x"), 3, 0x6f, 0]));
const constants = (value) => { try { return Module.imports(new Module(strings, { importedStringConstants: value })).length ? "off" : "on"; } catch (error) { return error.name; } };
log(constants("s"), constants({ toString: () => "s" }), constants(null), constants(undefined), constants(1), constants(Symbol()));
/* v8:
"on" "off" "on" "off"
"off" "off" "off" "off" "off" "off"
"on" "off" "off" "off" "off" "off"
spidermonkey:
"on" "on" "TypeError" "on"
"off" "TypeError" "TypeError" "TypeError" "off" "off"
"on" "on" "off" "off" "off" "TypeError"
javascriptcore:
"on" "on" "TypeError" "TypeError"
"off" "off" "off" "TypeError" "TypeError" "TypeError"
"on" "TypeError" "TypeError" "off" "TypeError" "TypeError"
test262:
throws ReferenceError
*/
