// not yet: v8, spidermonkey, javascriptcore
// The values of a payload are converted to the types of the tag like an argument of a function (WebAssembly JavaScript Interface §5.9, step 7.2, and §5.6, ToWebAssemblyValue): *undefined* is NaN for a number with a fraction, and no
// BigInt.
const { Exception, Tag } = WebAssembly;
const payload = (type) => { const tag = new Tag({ parameters: [type] }); try { return new Exception(tag, [undefined]).getArg(tag, 0); } catch (error) { return error.name; } };
log(payload("i32"), payload("f32"), payload("f64"), payload("i64"), payload("externref"), payload("anyfunc"));
/* v8:
0 0 0 0n undefined "TypeError"
spidermonkey, javascriptcore:
0 NaN NaN "TypeError" undefined "TypeError"
test262:
throws ReferenceError
*/
