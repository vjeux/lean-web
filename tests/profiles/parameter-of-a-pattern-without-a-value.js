// not yet: spidermonkey
// A parameter has no value before its place in the list is reached, and who asks for it earlier gets a ReferenceError (§10.2.11, §9.1.1.1.6). In SpiderMonkey a name of a pattern is `undefined` then, whoever asks,
// once a function inside uses the name or there is an `eval` or a `with`, wherever in the function that is; and what is written to it stays until its own value comes. It does as the standard says when there is
// none of these, when no pattern is around the name, and for `let` and `catch`.
const seen = (name, f) => { let value = 'nothing'; try { f((other) => { value = other; }); } catch (error) { value = error.name; } log(name, value); };
seen('an array', (say) => (([p = (() => say(p))()] = []) => 0)());
seen('an object', (say) => (({ p = (() => say(p))() }) => 0)({}));
seen('a later name', (say) => (([p = (() => say(typeof q))(), q] = []) => 0)());
seen('a name that is written', (say) => (([p = (() => { p = 'written'; })()] = []) => say(p))());
seen('a name that is written, and read before its value comes', (say) => (([p = (() => { p = 'written'; return p; })()] = []) => say(p))());
seen('a later name that is written, and read before its value comes', (say) => (([p = (() => { q = 'written'; say(q); })(), q] = []) => 0)());
seen('the pattern itself', (say) => (([p = say(p)] = []) => 0)());
seen('an array, a function in the body', (say) => (([p = say(p)]) => { () => p; })([]));
seen('an array, an eval in the body', (say) => (([p = say(p)]) => { eval(''); })([]));
seen('an object, a function in the body', (say) => (({ p = say(p) }) => { () => p; })({}));
seen('a key, a with in the body', (say) => (({ [say(p)]: q, r: p }) => { with ({}); })({}));
seen('a key, nothing in the body', (say) => (({ [say(p)]: q, r: p }) => { p; })({}));
seen('no pattern, a function in the body', (say) => ((p = say(p)) => { () => p; })());
seen('no pattern', (say) => ((p = (() => say(p))()) => 0)());
seen('let', (say) => { let [p = (() => say(p))()] = []; });
seen('catch', (say) => { try { throw []; } catch ([p = (() => say(p))()]) { } });
/* v8, javascriptcore, test262:
"an array" "ReferenceError"
"an object" "ReferenceError"
"a later name" "ReferenceError"
"a name that is written" "ReferenceError"
"a name that is written, and read before its value comes" "ReferenceError"
"a later name that is written, and read before its value comes" "ReferenceError"
"the pattern itself" "ReferenceError"
"an array, a function in the body" "ReferenceError"
"an array, an eval in the body" "ReferenceError"
"an object, a function in the body" "ReferenceError"
"a key, a with in the body" "ReferenceError"
"a key, nothing in the body" "ReferenceError"
"no pattern, a function in the body" "ReferenceError"
"no pattern" "ReferenceError"
"let" "ReferenceError"
"catch" "ReferenceError"
spidermonkey:
"an array" undefined
"an object" undefined
"a later name" "undefined"
"a name that is written" undefined
"a name that is written, and read before its value comes" "written"
"a later name that is written, and read before its value comes" "written"
"the pattern itself" "ReferenceError"
"an array, a function in the body" undefined
"an array, an eval in the body" undefined
"an object, a function in the body" undefined
"a key, a with in the body" undefined
"a key, nothing in the body" "ReferenceError"
"no pattern, a function in the body" "ReferenceError"
"no pattern" "ReferenceError"
"let" "ReferenceError"
"catch" "ReferenceError"
*/
