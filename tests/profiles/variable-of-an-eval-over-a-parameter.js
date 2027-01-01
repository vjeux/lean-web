// not yet: javascriptcore
// Where a parameter has an initializer, what the body declares stands in an environment of its own (§10.2.11, step 28), and so does what an `eval` there declares (§19.2.1.3). In JavaScriptCore the body goes on with the
// parameter, unless it declares a variable of that name itself.
log('another parameter', ((a, b = a) => { eval('var a = 5'); return [a, b]; })(1).join());
log('its own', ((a = 1) => { eval('var a = 5'); return a; })().toString());
log('without a value', String(((a, b = a) => { eval('var a'); return a; })(1)));
log('a function', ((a, b = a) => { eval('function a() {}'); return typeof a; })(1));
log('read by the eval', ((a, b = a) => eval('var a = 5; a'))(1));
log('read by a function of the eval', ((a, b = a) => eval('var a = 5; () => a')())(1));
log('read by a parameter', ((a, b = () => a) => { eval('var a = 5'); return [a, b()]; })(1).join());
log('declared there, too', ((a, b = a) => { var a; eval('a = 5'); return [a, b]; })(1).join());
log('without an initializer', ((a, b) => { eval('var a = 5'); return a; })(1));
log('another name', ((a, b = a) => { eval('var c = 5'); return c; })(1));
/* v8, spidermonkey, test262:
"another parameter" "5,1"
"its own" "5"
"without a value" "undefined"
"a function" "function"
"read by the eval" 5
"read by a function of the eval" 5
"read by a parameter" "5,1"
"declared there, too" "5,1"
"without an initializer" 5
"another name" 5
javascriptcore:
"another parameter" "1,1"
"its own" "1"
"without a value" "1"
"a function" "number"
"read by the eval" 5
"read by a function of the eval" 5
"read by a parameter" "1,1"
"declared there, too" "5,1"
"without an initializer" 5
"another name" 5
*/
