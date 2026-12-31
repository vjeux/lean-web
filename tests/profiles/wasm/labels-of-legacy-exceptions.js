// not yet: v8, spidermonkey, javascriptcore
// Which labels the instructions of legacy exceptions can have. By the document on them any label is one for `delegate`, and any of a catch for `rethrow`, wherever they stand (Validation). A line for each module:
// `try delegate 0` in the function, in the body of a `try`, in a block and in a catch; the first one behind `unreachable`; `rethrow` in a catch, and in a block of that catch behind `unreachable`.
const isValid = (...code) => WebAssembly.validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 13, 3, 1, 0, 0, 10, code.length + 4, 1, code.length + 2, 0, ...code, 11));
log('to the function', isValid(6, 0x40, 0x18, 0));
log('to a try', isValid(6, 0x40, 6, 0x40, 0x18, 0, 0x19, 11));
log('to a block', isValid(2, 0x40, 6, 0x40, 0x18, 0, 11));
log('to a catch', isValid(6, 0x40, 7, 0, 6, 0x40, 0x18, 0, 11));
log('to the function, never reached', isValid(0, 6, 0x40, 0x18, 0));
log('again in a catch', isValid(6, 0x40, 7, 0, 9, 0, 11));
log('again in a block, never reached', isValid(6, 0x40, 7, 0, 0, 2, 0x40, 9, 1, 11, 11));
/* v8, spidermonkey:
"to the function" true
"to a try" true
"to a block" true
"to a catch" true
"to the function, never reached" true
"again in a catch" true
"again in a block, never reached" true
javascriptcore:
"to the function" true
"to a try" true
"to a block" false
"to a catch" false
"to the function, never reached" false
"again in a catch" true
"again in a block, never reached" false
test262:
throws ReferenceError
*/
