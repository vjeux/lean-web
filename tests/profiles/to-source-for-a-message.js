// not yet: spidermonkey
// Nothing of a value is asked for to write the message of an error. SpiderMonkey asks a value for `toSource` when it is the default of a pattern, comes from `?:`, or is called by a built-in function. It does not
// where the program calls, iterates or constructs it by an expression that it can write into the message.
for (const code of ['const [[a] = o] = [];', 'const { a: [b] = o } = {};', '(([a] = o) => 0)();', '(1 ? o : 0)();', 'Array.from({ [Symbol.iterator]: o });', 'const [a] = o;', 'o();', '(0, o)();', '[o][0]();', 'for (const a of o);', 'new o();']) {
  let times = 0;
  const o = new Proxy({}, { get(target, key) { if (key === 'toSource') times += 1; return undefined; } });
  try { new Function('o', code)(o); } catch (error) { log(code, times, error.name); }
}
/* v8, javascriptcore, test262:
"const [[a] = o] = [];" 0 "TypeError"
"const { a: [b] = o } = {};" 0 "TypeError"
"(([a] = o) => 0)();" 0 "TypeError"
"(1 ? o : 0)();" 0 "TypeError"
"Array.from({ [Symbol.iterator]: o });" 0 "TypeError"
"const [a] = o;" 0 "TypeError"
"o();" 0 "TypeError"
"(0, o)();" 0 "TypeError"
"[o][0]();" 0 "TypeError"
"for (const a of o);" 0 "TypeError"
"new o();" 0 "TypeError"
spidermonkey:
"const [[a] = o] = [];" 1 "TypeError"
"const { a: [b] = o } = {};" 1 "TypeError"
"(([a] = o) => 0)();" 1 "TypeError"
"(1 ? o : 0)();" 1 "TypeError"
"Array.from({ [Symbol.iterator]: o });" 1 "TypeError"
"const [a] = o;" 0 "TypeError"
"o();" 0 "TypeError"
"(0, o)();" 0 "TypeError"
"[o][0]();" 0 "TypeError"
"for (const a of o);" 0 "TypeError"
"new o();" 0 "TypeError"
*/
