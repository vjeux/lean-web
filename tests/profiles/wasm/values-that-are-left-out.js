// not yet: v8, spidermonkey, javascriptcore
// An argument that is *undefined* is one that is left out when it is optional (Web IDL §3.6, step 15.4), so `set`, `grow` and the constructor of `Table` take the default value for it, *null* for a function (WebAssembly JavaScript Interface
// §5.4). The setter of an attribute has the value *undefined* when it is called without one (Web IDL §3.7.6, the attribute setter, step 1), which is 0 for a global of numbers.
const called = (f) => { try { return f(); } catch (error) { return `throws ${error.name}`; } };
const table = new WebAssembly.Table({ element: "anyfunc", initial: 1 });
log(called(() => table.set(0)), called(() => table.set(0, undefined)));
log(called(() => table.grow(1)), called(() => table.grow(1, undefined)));
log(called(() => new WebAssembly.Table({ element: "anyfunc", initial: 1 }, undefined).get(0)));
log(called(() => new WebAssembly.Global({ value: "anyfunc" }).value), called(() => new WebAssembly.Global({ value: "anyfunc" }, undefined).value));
const others = new WebAssembly.Table({ element: "externref", initial: 1 });
others.set(0, 1);
others.set(0, undefined);
log(others.get(0));
const global = new WebAssembly.Global({ value: "i32", mutable: true }, 7);
const { set } = Object.getOwnPropertyDescriptor(WebAssembly.Global.prototype, "value");
log(called(() => set.call(global)), global.value, called(() => set.call(global, undefined)), global.value);
/* v8:
undefined "throws TypeError"
1 "throws TypeError"
null
null "throws TypeError"
undefined
"throws TypeError" 7 undefined 0
spidermonkey:
undefined "throws TypeError"
1 "throws TypeError"
"throws TypeError"
null "throws TypeError"
undefined
"throws TypeError" 7 undefined 0
javascriptcore:
undefined "throws TypeError"
1 "throws TypeError"
"throws TypeError"
null null
undefined
undefined 0 undefined 0
test262:
throws ReferenceError
*/
