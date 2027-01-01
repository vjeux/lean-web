// not yet: v8, spidermonkey, javascriptcore
// What a module is read from (WebAssembly JavaScript Interface §5, `[AllowResizable] AllowSharedBufferSource`): every buffer and every view, a `DataView` and a shared buffer too. One whose buffer is detached, or has become
// too short for it, has no bytes (Web IDL §2.13.34, get a copy of the bytes held by the buffer source), and no bytes are no module.
const module = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0];
const filled = (buffer) => (new Uint8Array(buffer).set(module), buffer);
const { Module, validate } = WebAssembly;
const valid = (source) => { try { return validate(source); } catch (error) { return error.name; } };
const compiled = (source) => { try { return new Module(source) instanceof Module; } catch (error) { return error.name; } };
log(valid(filled(new ArrayBuffer(8))), valid(new Uint8Array(module)), valid(new DataView(filled(new ArrayBuffer(8)))));
log(valid(filled(new SharedArrayBuffer(8))), valid(new Uint8Array(filled(new SharedArrayBuffer(8)))), valid(new DataView(filled(new SharedArrayBuffer(8)))));
const resizable = filled(new ArrayBuffer(8, { maxByteLength: 16 }));
const follows = new Uint8Array(resizable);
const fixed = new Uint8Array(resizable, 0, 8);
log(valid(resizable), valid(follows), valid(fixed));
resizable.resize(12);
log(valid(resizable), valid(follows), valid(fixed));
resizable.resize(4);
log(valid(fixed), compiled(fixed));
const detached = new Uint8Array(module);
detached.buffer.transfer();
log(valid(detached), compiled(detached));
/* v8:
true true "TypeError"
"TypeError" true "TypeError"
true true true
false false true
false "CompileError"
false "CompileError"
spidermonkey:
true true true
true true true
true true true
false false true
false "CompileError"
false "CompileError"
javascriptcore:
true true true
true true true
true true true
false false true
"TypeError" "TypeError"
"TypeError" "TypeError"
test262:
throws ReferenceError
*/
