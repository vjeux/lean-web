// not yet: v8, spidermonkey, javascriptcore
// The index that `getArg` of an exception gets is `[EnforceRange] unsigned long`, so one that is no number of 32 bits is a TypeError (Web IDL §3.2.4.9), and one behind the last argument a RangeError
// (WebAssembly JavaScript Interface §5.9, `getArg`, step 6).
const tag = new WebAssembly.Tag({ parameters: ["i32"] });
const exception = new WebAssembly.Exception(tag, [5]);
const called = (f) => { try { return f(); } catch (error) { return error.name; } };
log([0, "0", undefined, null, 0.5].map((index) => called(() => exception.getArg(tag, index))));
log([-1, 2 ** 32, NaN, Infinity, "a"].map((index) => called(() => exception.getArg(tag, index))));
log(called(() => exception.getArg(tag, 1)), called(() => exception.getArg(tag, 2 ** 32 - 1)));
// Both arguments are converted before the tag is compared (Web IDL §3.6, step 15).
log(called(() => exception.getArg(new WebAssembly.Tag({ parameters: [] }), { valueOf() { throw new EvalError(); } })));
/* v8:
array{ 0: 5 1: 5 2: "TypeError" 3: 5 4: 5 length-e-c: 5 }
array{ 0: "TypeError" 1: "TypeError" 2: "TypeError" 3: "TypeError" 4: "TypeError" length-e-c: 5 }
"RangeError" "RangeError"
"EvalError"
spidermonkey:
array{ 0: 5 1: 5 2: "TypeError" 3: 5 4: 5 length-e-c: 5 }
array{ 0: "TypeError" 1: "TypeError" 2: "TypeError" 3: "TypeError" 4: "TypeError" length-e-c: 5 }
"RangeError" "RangeError"
"TypeError"
javascriptcore:
array{ 0: 5 1: 5 2: "RangeError" 3: 5 4: 5 length-e-c: 5 }
array{ 0: "RangeError" 1: "RangeError" 2: "RangeError" 3: "RangeError" 4: "RangeError" length-e-c: 5 }
"RangeError" "RangeError"
"EvalError"
test262:
throws ReferenceError
*/
