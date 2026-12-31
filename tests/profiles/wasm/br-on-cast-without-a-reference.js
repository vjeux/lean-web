// not yet: v8, spidermonkey, javascriptcore
// `br_on_cast` and `br_on_cast_fail` whose label takes no reference. By the core specification (Instr_ok/br_on_cast, Instr_ok/br_on_cast_fail) the last type of the label is a reference that the type of what is handed on fits.
// The modules are (func (block (ref.null any) (br_on_cast 0 anyref i31ref) (drop))), the same with br_on_cast_fail, and the first one with (block (result i32) …) and a number behind the drop.
const isValid = (...code) => WebAssembly.validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 10, code.length + 4, 1, code.length + 2, 0, ...code, 11));
log(isValid(2, 0x40, 0xd0, 0x6e, 0xfb, 0x18, 3, 0, 0x6e, 0x6c, 0x1a, 11));
log(isValid(2, 0x40, 0xd0, 0x6e, 0xfb, 0x19, 3, 0, 0x6e, 0x6c, 0x1a, 11));
log(isValid(2, 0x7f, 0xd0, 0x6e, 0xfb, 0x18, 3, 0, 0x6e, 0x6c, 0x1a, 0x41, 0, 11, 0x1a));
/* v8, spidermonkey:
false
false
false
javascriptcore:
true
true
false
test262:
throws ReferenceError
*/
