// not yet: v8, spidermonkey, javascriptcore
// The types that JavaScript has names for: i32, i64, f32, f64, v128, externref and anyfunc for values, and anyfunc and externref for the elements of a table (WebAssembly JavaScript Interface §5.4, §5.5). Another name is a TypeError.
const { Global, Table, Tag } = WebAssembly;
const made = (f) => { try { f(); return true; } catch (error) { return false; } };
const names = ["externref", "anyfunc", "funcref", "anyref", "eqref", "i31ref", "structref", "arrayref", "nullref", "nullfuncref", "nullexternref", "exnref", "nullexnref"];
log(names.filter((value) => made(() => new Global({ value }))).join());
log(names.filter((element) => made(() => new Table({ element, initial: 1 }))).join());
log(names.filter((name) => made(() => new Tag({ parameters: [name] }))).join());
/* v8:
"externref,anyfunc,anyref,eqref,i31ref,structref,arrayref,exnref"
"externref,anyfunc,anyref,eqref,i31ref,structref,arrayref"
"externref,anyfunc,anyref,eqref,i31ref,structref,arrayref,exnref"
spidermonkey:
"externref,anyfunc,funcref,anyref,eqref,i31ref,structref,arrayref,nullref,nullfuncref,nullexternref"
"externref,anyfunc,funcref,anyref,eqref,i31ref,structref,arrayref,nullref,nullfuncref,nullexternref,nullexnref"
"externref,anyfunc,funcref,anyref,eqref,i31ref,structref,arrayref,nullref,nullfuncref,nullexternref,exnref,nullexnref"
javascriptcore:
"externref,anyfunc,funcref"
"externref,anyfunc,funcref"
"externref,anyfunc,funcref"
test262:
throws ReferenceError
*/
