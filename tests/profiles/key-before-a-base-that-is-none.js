// not yet: spidermonkey
// `undefined` and `null` have no properties, and the standard finds that before it converts the key (§6.2.5.5, GetValue). SpiderMonkey converts the key first where the property is read and then written. It does as
// the standard where it is only read, written, deleted or called.
let times = 0;
const key = { toString() { times += 1; return 'x'; } };
for (const code of ['nothing[key]++', '--nothing[key]', 'nothing[key] += 1', 'nothing[key] ??= 1', 'nothing[key]', 'nothing[key] = 1', 'delete nothing[key]', 'nothing[key]()']) for (const nothing of [undefined, null]) {
  times = 0;
  try { new Function('nothing', 'key', code)(nothing, key); } catch (error) { log(code, times, error.name); }
}
/* v8, javascriptcore, test262:
"nothing[key]++" 0 "TypeError"
"nothing[key]++" 0 "TypeError"
"--nothing[key]" 0 "TypeError"
"--nothing[key]" 0 "TypeError"
"nothing[key] += 1" 0 "TypeError"
"nothing[key] += 1" 0 "TypeError"
"nothing[key] ??= 1" 0 "TypeError"
"nothing[key] ??= 1" 0 "TypeError"
"nothing[key]" 0 "TypeError"
"nothing[key]" 0 "TypeError"
"nothing[key] = 1" 0 "TypeError"
"nothing[key] = 1" 0 "TypeError"
"delete nothing[key]" 0 "TypeError"
"delete nothing[key]" 0 "TypeError"
"nothing[key]()" 0 "TypeError"
"nothing[key]()" 0 "TypeError"
spidermonkey:
"nothing[key]++" 1 "TypeError"
"nothing[key]++" 1 "TypeError"
"--nothing[key]" 1 "TypeError"
"--nothing[key]" 1 "TypeError"
"nothing[key] += 1" 1 "TypeError"
"nothing[key] += 1" 1 "TypeError"
"nothing[key] ??= 1" 1 "TypeError"
"nothing[key] ??= 1" 1 "TypeError"
"nothing[key]" 0 "TypeError"
"nothing[key]" 0 "TypeError"
"nothing[key] = 1" 0 "TypeError"
"nothing[key] = 1" 0 "TypeError"
"delete nothing[key]" 0 "TypeError"
"delete nothing[key]" 0 "TypeError"
"nothing[key]()" 0 "TypeError"
"nothing[key]()" 0 "TypeError"
*/
