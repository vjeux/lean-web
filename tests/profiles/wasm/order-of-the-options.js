// not yet: v8, spidermonkey, javascriptcore
// Which members of its options a call that compiles reads, and when: those of the dictionary in the order of their names (Web IDL §3.2.17, step 4.1), which are `builtins` and `importedStringConstants`
// (WebAssembly JavaScript Interface §5). What a getter throws is thrown by the call.
const { validate } = WebAssembly;
const asked = (options) => {
  const seen = [];
  const noticed = new Proxy(options, {
    get(object, key) { seen.push(key); if (object[key] === "throws") throw new EvalError(); return object[key]; },
    has(object, key) { seen.push(`${key} in it`); return key in object; },
  });
  try { seen.push(validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0), noticed)); } catch (error) { seen.push(error.name); }
  return seen.join(", ");
};
log(asked({}));
log(asked({ builtins: [], importedStringConstants: "x" }));
log(asked({ builtins: "throws" }));
log(asked({ importedStringConstants: "throws" }));
/* v8:
"builtins, importedStringConstants in it, true"
"builtins, importedStringConstants in it, importedStringConstants, true"
"builtins, false"
"builtins, importedStringConstants in it, importedStringConstants, false"
spidermonkey:
"importedStringConstants, builtins, true"
"importedStringConstants, builtins, true"
"importedStringConstants, builtins, EvalError"
"importedStringConstants, EvalError"
javascriptcore:
"importedStringConstants, builtins, eagerValidate, true"
"importedStringConstants, builtins, eagerValidate, true"
"importedStringConstants, builtins, EvalError"
"importedStringConstants, EvalError"
test262:
throws ReferenceError
*/
