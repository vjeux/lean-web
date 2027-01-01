// not yet: v8, spidermonkey, javascriptcore
// When the constructor of `Exception` reads its options (WebAssembly JavaScript Interface §5.9): all arguments are converted before its steps begin (Web IDL §3.6, step 15), so before a value of the payload is.
const { Exception, Tag } = WebAssembly;
const tag = new Tag({ parameters: ["i32"] });
const seen = (f) => { const all = []; try { f(all); } catch (error) { all.push(error.name); } return all.join(", "); };
log(seen((all) => new Exception(tag, [{ valueOf() { all.push("the value"); return 1; } }], { get traceStack() { all.push("the option"); return false; } })));
log(seen((all) => new Exception(tag, [{ valueOf() { all.push("the value"); return 1; } }], 1)));
log(seen((all) => new Exception(1, [], { get traceStack() { all.push("the option"); return false; } })));
/* v8, javascriptcore:
"the value, the option"
"the value, TypeError"
"TypeError"
spidermonkey:
"the option, the value"
"TypeError"
"TypeError"
test262:
throws ReferenceError
*/
