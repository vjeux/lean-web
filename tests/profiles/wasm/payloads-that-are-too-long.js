// not yet: v8, spidermonkey, javascriptcore
// A payload has as many values as the tag has types, or the constructor of `Exception` throws a TypeError before it converts one of them (WebAssembly JavaScript Interface §5.9, step 5).
const { Exception, Tag } = WebAssembly;
const made = (f) => { try { return f() instanceof Exception ? "an exception" : f; } catch (error) { return error.name; } };
const one = new Tag({ parameters: ["i32"] }), two = new Tag({ parameters: ["i32", "i32"] });
const throws = { valueOf() { throw new EvalError(); } };
log(made(() => new Exception(one, [1, 2])), made(() => new Exception(one, [throws, 2])), made(() => new Exception(two, [throws])));
try { log(new Exception(one, [1, 2]).getArg(one, 1)); } catch (error) { log(error.name); }
/* v8, javascriptcore:
"TypeError" "TypeError" "TypeError"
"TypeError"
spidermonkey:
"an exception" "EvalError" "EvalError"
"RangeError"
test262:
throws ReferenceError
*/
