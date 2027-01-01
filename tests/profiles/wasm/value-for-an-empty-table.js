// not yet: v8, spidermonkey, javascriptcore
// The second argument of the constructor of `Table` is converted to the type of its elements, also when the table has none (WebAssembly JavaScript Interface §5.4, step 9.1).
const { Table } = WebAssembly;
const made = (f) => { try { return f().length; } catch (error) { return error.name; } };
log(made(() => new Table({ element: "anyfunc", initial: 0 }, {})), made(() => new Table({ element: "anyfunc", initial: 1 }, {})));
/* v8:
0 "TypeError"
spidermonkey, javascriptcore:
"TypeError" "TypeError"
test262:
throws ReferenceError
*/
