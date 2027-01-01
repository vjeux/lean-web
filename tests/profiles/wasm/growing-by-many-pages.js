// not yet: v8, spidermonkey, javascriptcore
// By how many pages a memory with 64-bit addresses can grow: the number is one of 64 bits, and a memory that would be too large stays as it is, with a RangeError (WebAssembly JavaScript Interface §5.3, `grow`, and AddressValueToU64).
const { Memory } = WebAssembly;
const grown = (by) => {
  const memory = new Memory({ address: "i64", initial: 1n });
  try { memory.grow(by); } catch (error) { return error.name; }
  return memory.buffer.byteLength / 65536;
};
log(grown(1n), grown(2n ** 32n), grown(2n ** 32n + 1n), grown(2n ** 63n + 2n), grown(2n ** 64n - 1n));
/* v8:
2 1 2 3 "RangeError"
spidermonkey, javascriptcore:
2 "RangeError" "RangeError" "RangeError" "RangeError"
test262:
throws ReferenceError
*/
