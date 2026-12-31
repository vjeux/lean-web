// not yet: javascriptcore
// The code of an `eval` in a parameter declares its variables and functions for the parameters (§10.2.11, §19.2.1.3), and what a block around the function has is not in their way. JavaScriptCore refuses such
// a name when a block, a loop, a `switch` or the block of a `catch` around the function declares it, before the function or behind it, up to the next function or class; not when the name is that of the error. It
// refuses the name of a function expression in its own parameters, too.
const called = (code) => { try { return new Function(code)(); } catch (error) { return error.name; } };
const taking = (code) => `function f(a = eval('${code}')) { return 'called'; }`;
log('its own name', called(`{ ${taking('function f() { }')} return f(); }`), called(`${taking('function f() { }')} return f();`));
log('others', called(`{ let g; ${taking('function g() { }')} return f(); }`), called(`{ let g; ${taking('var g;')} return f(); }`), called(`{ ${taking('var g;')} let g; return f(); }`), called(`{ ${taking('var h;')} let g; return f(); }`));
log('a loop, a switch', called(`for (let g of [1]) { ${taking('var g;')} return f(); }`), called(`switch (1) { case 1: ${taking('var g;')} return f(); class g { } }`));
log('a catch, a method', called(`try { throw 1; } catch (g) { ${taking('var g;')} return f(); }`), called(`{ let g; return ({ m(a = eval('var g;')) { return 'called'; } }).m(); }`), called(`{ let g; return new class { m(a = eval('var g;')) { return 'called'; } }().m(); }`));
log('a named expression', called(`return (function f(a = eval('var f;')) { return 'called'; })();`));
log('a function between', called(`{ let g; return (() => { ${taking('var g;')} return f(); })(); }`));
/* v8, spidermonkey, test262:
"its own name" "called" "called"
"others" "called" "called" "called" "called"
"a loop, a switch" "called" "called"
"a catch, a method" "called" "called" "called"
"a named expression" "called"
"a function between" "called"
javascriptcore:
"its own name" "SyntaxError" "called"
"others" "SyntaxError" "SyntaxError" "SyntaxError" "called"
"a loop, a switch" "SyntaxError" "SyntaxError"
"a catch, a method" "called" "SyntaxError" "called"
"a named expression" "SyntaxError"
"a function between" "called"
*/
