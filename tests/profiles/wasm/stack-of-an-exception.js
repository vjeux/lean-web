// not yet: v8, spidermonkey, javascriptcore
// Where the stack of an exception is that was made with `traceStack` (WebAssembly JavaScript Interface §5.9): in its slot [[Stack]], which the getter `stack` of the prototype gives. So the object has no property of its own, and
// nothing can set one.
const { Exception, Tag } = WebAssembly;
const made = new Exception(new Tag({ parameters: [] }), [], { traceStack: true });
log(Object.hasOwn(made, "stack"), Reflect.set(made, "stack", 1), made.stack === 1);
/* v8:
true true true
spidermonkey, javascriptcore:
false false false
test262:
throws ReferenceError
*/
