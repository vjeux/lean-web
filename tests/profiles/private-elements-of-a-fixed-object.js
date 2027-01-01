// Disallow Adding New Private Fields to Non-extensible Objects, a proposal that JavaScriptCore alone has: a private element is not put on an object that is not extensible, and a Proxy
// is asked, once for all private methods of a class and once for each private field.
const attempt = (f) => { try { log(f()); } catch (e) { log(e instanceof Error ? e.name : String(e)); } };
class Give { constructor(o) { return o; } }
class Field extends Give { #a = 1; static has(o) { return #a in o; } }
class Method extends Give { #m() {} static has(o) { return #m in o; } }
class Getter extends Give { get #g() { return 1; } static has(o) { return #g in o; } }
class Both extends Give { #m() {} #a = log("initializer"); static has(o) { return #m in o; } }
class Nothing extends Give { b = 1; }
for (const C of [Field, Method, Getter, Both]) attempt(() => { const o = Object.preventExtensions({}); new C(o); return C.name + " " + C.has(o); });
for (const C of [Field, Method, Getter, Both]) attempt(() => { const o = {}; new C(o); return C.name + " " + C.has(o); });
for (const C of [Field, Method, Getter, Both, Nothing]) attempt(() => { const p = new Proxy({}, { isExtensible(t) { log("trap"); return Reflect.isExtensible(t); } }); new C(p); return C.name + " " + (C.has ? C.has(p) : ""); });
for (const C of [Field, Method, Getter, Both]) attempt(() => { const p = new Proxy({}, { isExtensible(t) { throw "from the trap"; } }); new C(p); return C.name + " " + C.has(p); });
for (const C of [Field, Method]) attempt(() => { const p = new Proxy(Object.preventExtensions({}), {}); new C(p); return C.name + " " + C.has(p); });
class Two extends Give { #a = 1; #b = 2; static has(o) { return [#a in o, #b in o]; } }
attempt(() => { let n = 0; const p = new Proxy({}, { isExtensible(t) { n++; if (n === 2) Object.preventExtensions(t); return Reflect.isExtensible(t); } }); try { new Two(p); } catch (e) { log(e.name); } return n + " " + Two.has(p); });
class Twice extends Give { #a = 1; #m() {} }
attempt(() => { const o = {}; new Twice(o); Object.preventExtensions(o); new Twice(o); });
/* v8, spidermonkey:
"Field true"
"Method true"
"Getter true"
"initializer"
"Both true"
"Field true"
"Method true"
"Getter true"
"initializer"
"Both true"
"Field true"
"Method true"
"Getter true"
"initializer"
"Both true"
"Nothing "
"Field true"
"Method true"
"Getter true"
"initializer"
"Both true"
"Field true"
"Method true"
"0 true,true"
"TypeError"
javascriptcore, test262:
"TypeError"
"TypeError"
"TypeError"
"TypeError"
"Field true"
"Method true"
"Getter true"
"initializer"
"Both true"
"trap"
"Field true"
"trap"
"Method true"
"trap"
"Getter true"
"trap"
"initializer"
"trap"
"Both true"
"Nothing "
"from the trap"
"from the trap"
"from the trap"
"from the trap"
"TypeError"
"TypeError"
"TypeError"
"2 true,false"
"TypeError"
*/
