// not yet: v8, spidermonkey, javascriptcore
// Code that is never reached and is not valid, or is no code. By the core specification (Validation Algorithm) only an operand that is missing can be of any type, and only in the block that `unreachable` stands in: a
// block behind it begins with an empty stack. Behind `unreachable` are: i64.const 0, i32.add; `br_on_cast 0 anyref i31ref` in a block with an i32 for its result; a block with an i32.add in it; one that leaves a
// value. Then come marks that belong to no such block, which the binary grammar does not have: an `else` in a block and a second one in an `if`, both never reached, and an `else` that is reached.
const isValid = (...code) => WebAssembly.validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 10, code.length + 4, 1, code.length + 2, 0, ...code, 11));
log(isValid(0, 0x42, 0, 0x6a, 0x1a));
log(isValid(2, 0x7f, 0, 0xfb, 0x18, 3, 0, 0x6e, 0x6c, 0, 11, 0x1a));
log(isValid(0, 2, 0x40, 0x6a, 0x1a, 11));
log(isValid(0, 2, 0x40, 0x41, 0, 11));
log('else', isValid(0, 2, 0x40, 5, 11), isValid(0, 4, 0x40, 5, 5, 11), isValid(2, 0x40, 5, 11));
/* v8, spidermonkey:
false
false
false
false
"else" false false false
javascriptcore:
true
true
true
true
"else" true true false
test262:
throws ReferenceError
*/
