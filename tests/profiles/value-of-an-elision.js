// not yet: spidermonkey, javascriptcore
// An elision in a pattern steps over an element and does not read its value (§8.6.2, §13.15.5.5). SpiderMonkey and JavaScriptCore read it.
const values = (label) => { let n = 0; return { [Symbol.iterator]: () => ({ next: () => { const own = (n += 1); return { done: false, get value() { log(label, own); return own; } }; } }) }; };
{ const [, a] = values('const'); }
{ let a; [, , a] = values('assigned'); }
(([, a]) => a)(values('parameter'));
{ const [a, , ...[b]] = { [Symbol.iterator]: () => ({ n: 0, next() { const own = (this.n += 1); return { done: own > 3, get value() { log('rest', own); return own; } }; } }) }; }
/* v8, test262:
"const" 2
"assigned" 3
"parameter" 2
"rest" 1
"rest" 3
spidermonkey, javascriptcore:
"const" 1
"const" 2
"assigned" 1
"assigned" 2
"assigned" 3
"parameter" 1
"parameter" 2
"rest" 1
"rest" 2
"rest" 3
*/
