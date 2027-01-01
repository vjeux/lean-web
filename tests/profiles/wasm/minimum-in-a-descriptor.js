// not yet: v8, spidermonkey, javascriptcore
// The descriptor of a memory or a table says with `initial` how large it is at first, and no member of it is called `minimum` (WebAssembly JavaScript Interface §5.3, §5.4).
const { Memory, Table } = WebAssembly;
const made = (f) => { try { return f(); } catch (error) { return error.name; } };
log(made(() => new Memory({ minimum: 1 }).buffer.byteLength), made(() => new Table({ element: "externref", minimum: 1 }).length));
log(made(() => new Memory({ initial: 1, minimum: 1 }).buffer.byteLength), made(() => new Memory({ initial: 1, get minimum() { return log("asked"); } }).buffer.byteLength));
/* v8, spidermonkey:
"TypeError" "TypeError"
65536 65536
javascriptcore:
65536 1
"asked"
"TypeError" 65536
test262:
throws ReferenceError
*/
