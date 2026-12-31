// not yet: v8, spidermonkey, javascriptcore
// Bytes that end inside of an instruction with two operands. `WebAssembly.validate` says whether bytes are a valid module, and *false* when they are none (JavaScript Interface, WebAssembly Namespace); it throws for nothing but
// an argument that is no buffer. The operands of `memory.init`, `memory.copy`, `memory.fill` and `table.init` are cut off behind the first one.
const { validate } = WebAssembly;
const ask = (...code) => {
  try {
    return validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 5, 3, 1, 0, 1, 10, code.length + 3, 1, code.length + 1, 0, ...code));
  } catch (e) {
    return `throws ${e}`;
  }
};
log('memory.init', ask(0, 0xfc, 8, 0));
log('memory.copy', ask(0, 0xfc, 10, 0));
log('memory.fill', ask(0, 0xfc, 11));
log('table.init', ask(0, 0xfc, 12, 0));
/* v8, javascriptcore:
"memory.init" false
"memory.copy" false
"memory.fill" false
"table.init" false
spidermonkey:
"memory.init" "throws out of memory"
"memory.copy" "throws out of memory"
"memory.fill" false
"table.init" "throws out of memory"
test262:
throws ReferenceError
*/
