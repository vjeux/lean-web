// not yet: javascriptcore
// `f.call(this, a, b)` has its function before it evaluates the arguments (§13.3.6.1, §13.3.8.1). In JavaScriptCore `f.call` with a spread argument looks at the variable `f` once more behind them: when one of
// them has given it another value, that one is called. A function that another one uses, a property, a plain call and `apply` are not read again.
const shown = (name, body) => { let value; try { value = body(); } catch (error) { value = error.name; } log(name, value); };
shown('a spread argument', () => { let f = () => 1; return f.call(0, ...[f = () => 2]); });
shown('one behind it', () => { let f = () => 1; return f.call(0, f = () => 2, ...[]); });
shown('no function any more', () => { let f = () => 1; return f.call(0, f = 0, ...[]); });
shown('without one', () => { let f = () => 1; return f.call(0, f = () => 2); });
shown('a name that a function uses', () => { let f = () => 1; const g = () => f; return f.call(0, f = () => 2, ...[]); });
shown('a property', () => { const o = { f: () => 1 }; return o.f.call(0, o.f = () => 2, ...[]); });
shown('a call', () => { let f = () => 1; return f(f = () => 2, ...[]); });
shown('another method', () => { let o = { m: () => 1 }; return o.m(o = { m: () => 2 }, ...[]); });
shown('apply', () => { let f = () => 1; return f.apply(0, [f = () => 2, ...[]]); });
/* v8, spidermonkey, test262:
"a spread argument" 1
"one behind it" 1
"no function any more" 1
"without one" 1
"a name that a function uses" 1
"a property" 1
"a call" 1
"another method" 1
"apply" 1
javascriptcore:
"a spread argument" 2
"one behind it" 2
"no function any more" "TypeError"
"without one" 1
"a name that a function uses" 1
"a property" 1
"a call" 1
"another method" 1
"apply" 1
*/
