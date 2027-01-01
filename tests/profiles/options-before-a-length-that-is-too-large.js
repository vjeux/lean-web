// not yet: v8
// The length of a new ArrayBuffer is an index before its options are looked at (§25.1.4.1). V8 asks the options first for a length above 2^53 - 1, which is an error either way.
for (const kind of [ArrayBuffer, SharedArrayBuffer]) {
  for (const length of [2 ** 53, Infinity, -1, 8]) {
    let asked = false;
    try { log(kind.name, length, new kind(length, { get maxByteLength() { asked = true; return 8; } }).maxByteLength, asked); } catch (error) { log(kind.name, length, error.name, asked); }
  }
}
/* v8:
"ArrayBuffer" 9007199254740992 "RangeError" true
"ArrayBuffer" Infinity "RangeError" true
"ArrayBuffer" -1 "RangeError" false
"ArrayBuffer" 8 8 true
"SharedArrayBuffer" 9007199254740992 "RangeError" true
"SharedArrayBuffer" Infinity "RangeError" true
"SharedArrayBuffer" -1 "RangeError" false
"SharedArrayBuffer" 8 8 true
spidermonkey, javascriptcore, test262:
"ArrayBuffer" 9007199254740992 "RangeError" false
"ArrayBuffer" Infinity "RangeError" false
"ArrayBuffer" -1 "RangeError" false
"ArrayBuffer" 8 8 true
"SharedArrayBuffer" 9007199254740992 "RangeError" false
"SharedArrayBuffer" Infinity "RangeError" false
"SharedArrayBuffer" -1 "RangeError" false
"SharedArrayBuffer" 8 8 true
*/
