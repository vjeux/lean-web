// not yet: javascriptcore
// What `Promise.withResolvers` gives has `promise`, `resolve` and `reject`, in this order (§27.2.4.9). In JavaScriptCore `promise` is the last.
log(Object.keys(Promise.withResolvers()));
/* v8, spidermonkey, test262:
array{ 0: "promise" 1: "resolve" 2: "reject" length-e-c: 3 }
javascriptcore:
array{ 0: "resolve" 1: "reject" 2: "promise" length-e-c: 3 }
*/
