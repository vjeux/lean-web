// not yet: v8, spidermonkey, javascriptcore
// `instantiate` with a module reads the imports in the call, and instantiates in a task of its own (WebAssembly JavaScript Interface §5, asynchronously instantiate a WebAssembly module, steps 5 and 6). So its start function has not run
// when the call is over.
// (module (import "m" "f" (func)) (start 0))
const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 2, 7, 1, 1, 0x6d, 1, 0x66, 0, 0, 8, 1, 0);
const seen = [];
const imports = { get m() { seen.push("the import"); return { f() { seen.push("the start function"); } }; } };
WebAssembly.instantiate(new WebAssembly.Module(bytes), imports);
log(seen.join(", "));
/* v8:
"the import, the start function"
spidermonkey, javascriptcore:
"the import"
test262:
throws ReferenceError
*/
