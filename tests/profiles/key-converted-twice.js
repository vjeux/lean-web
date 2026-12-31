// not yet: v8
// The standard keeps the converted key of a property that is read and then written in the Reference Record (§6.2.5.5, GetValue; §13.4.2.1, §13.15.2). V8 converts it a second time to write: for `++` and `--`, for
// each assignment that reads first, and not when there is nothing to write.
let times = 0;
const key = { toString() { times += 1; return 'x'; } };
for (const code of ['object[key]++', '--object[key]', 'object[key] += 1', 'object[key] &&= 1', 'object[key] ??= 1', 'object[key] = 1', 'object[key]', 'delete object[key]']) {
  times = 0;
  new Function('object', 'key', code)({ x: 1 }, key);
  log(code, times);
}
/* v8:
"object[key]++" 2
"--object[key]" 2
"object[key] += 1" 2
"object[key] &&= 1" 2
"object[key] ??= 1" 1
"object[key] = 1" 1
"object[key]" 1
"delete object[key]" 1
spidermonkey, javascriptcore, test262:
"object[key]++" 1
"--object[key]" 1
"object[key] += 1" 1
"object[key] &&= 1" 1
"object[key] ??= 1" 1
"object[key] = 1" 1
"object[key]" 1
"delete object[key]" 1
*/
