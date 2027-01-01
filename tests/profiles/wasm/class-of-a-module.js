// not yet: v8, spidermonkey, javascriptcore
// What the class `WebAssembly.Module` inherits from: %AbstractModuleSource% of TC39's Source Phase Imports, and its prototype object from that one's, whose getter says what kind of source an object is
// (WebAssembly's proposal for ECMAScript modules, `document/js-api/index.bs`, Modules, 1 and 2).
const ofTheClass = Object.getPrototypeOf(WebAssembly.Module), ofItsObjects = Object.getPrototypeOf(WebAssembly.Module.prototype);
log(ofTheClass === Function.prototype, ofItsObjects === Object.prototype);
log(ofTheClass.name, ofTheClass.prototype === ofItsObjects);
const tag = Object.getOwnPropertyDescriptor(ofItsObjects, Symbol.toStringTag)?.get;
log(tag?.call(new WebAssembly.Module(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0))), tag?.call({}));
/* v8:
false false
"AbstractModuleSource" true
"WebAssembly.Module" undefined
spidermonkey, javascriptcore:
true true
"" false
undefined undefined
test262:
throws ReferenceError
*/
