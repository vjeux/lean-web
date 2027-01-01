// SpiderMonkey has an error of its own, and throws it where calls are nested too deep and where a String would be too long. The others have a RangeError there.
const say = (name, f) => { try { log(name, typeof f()); } catch (e) { log(name, e.name, Object.prototype.toString.call(e), e instanceof RangeError, e instanceof Error); } };
const own = (object, name) => { const p = Object.getOwnPropertyDescriptor(object, name); return p === undefined ? '-' : [typeof p.value, p.writable, p.enumerable, p.configurable].join(); };
const Internal = globalThis.InternalError;
log(typeof Internal, own(globalThis, 'InternalError'));
if (Internal) {
  log(Internal.name, Internal.length, Object.getPrototypeOf(Internal) === Error, Object.getPrototypeOf(Internal.prototype) === Error.prototype);
  log(own(Internal, 'prototype'), own(Internal.prototype, 'constructor'), own(Internal.prototype, 'name'), own(Internal.prototype, 'message'));
  const e = Internal('a', { cause: 1 });
  log(e.name, e.message, e.cause, own(e, 'message'), own(e, 'cause'), Object.prototype.toString.call(Internal.prototype), new (class extends Internal {})('b').name);
}
const deep = () => deep() + 1;
say('calls', deep);
say('a getter', () => { const o = { get a() { return this.a + 1; } }; return o.a; });
say('toString', () => { const o = { toString() { return 'x' + this; } }; return String(o); });
const long = (join) => { let s = 'x'.repeat(2 ** 28); for (let i = 0; i < 8; i++) s = join(s); return s; };
say('+', () => long((s) => s + s));
say('a template', () => long((s) => `${s}${s}`));
say('concat', () => long((s) => s.concat(s)));
say('repeat', () => 'ab'.repeat(2 ** 31));
say('padEnd', () => 'a'.padEnd(2 ** 32));
/* v8, javascriptcore, test262:
"undefined" "-"
"calls" "RangeError" "[object Error]" true true
"a getter" "RangeError" "[object Error]" true true
"toString" "RangeError" "[object Error]" true true
"+" "RangeError" "[object Error]" true true
"a template" "RangeError" "[object Error]" true true
"concat" "RangeError" "[object Error]" true true
"repeat" "RangeError" "[object Error]" true true
"padEnd" "RangeError" "[object Error]" true true
spidermonkey:
"function" "function,true,false,true"
"InternalError" 1 true true
"object,false,false,false" "function,true,false,true" "string,true,false,true" "string,true,false,true"
"InternalError" "a" 1 "string,true,false,true" "number,true,false,true" "[object Object]" "InternalError"
"calls" "InternalError" "[object Error]" false true
"a getter" "InternalError" "[object Error]" false true
"toString" "InternalError" "[object Error]" false true
"+" "InternalError" "[object Error]" false true
"a template" "InternalError" "[object Error]" false true
"concat" "InternalError" "[object Error]" false true
"repeat" "RangeError" "[object Error]" true true
"padEnd" "RangeError" "[object Error]" true true
*/
