// parse
// not yet: javascriptcore
// A generator in an expression cannot be called `yield`, nor an async function `await` (§15.5, §15.8), and in a module nothing can be called `await`
// (§13.1.1). JavaScriptCore takes these names with an escape, and in a module `await` also without one, when the function is not async.
// also: a(async function aw\u0061it(){})
// also: a(async function*aw\u0061it(){})
// also: a+async function aw\u0061it(){}
// also: a+async function*aw\u0061it(){}
// also: a=>async function aw\u0061it(){}
// also: a=>async function*aw\u0061it(){}
// also: a=async function aw\u0061it(){}
// also: a=async function*aw\u0061it(){}
// also: a?async function aw\u0061it(){}:a
// also: a?async function*aw\u0061it(){}:a
// also: !async function aw\u0061it(){}
// also: !async function*aw\u0061it(){}
// also: (async function aw\u0061it(){})
// also: (async function*aw\u0061it(){})
// also: +async function aw\u0061it(){}
// also: +async function*aw\u0061it(){}
// also: -async function aw\u0061it(){}
// also: -async function*aw\u0061it(){}
// also: [async function aw\u0061it(){}]
// also: [async function*aw\u0061it(){}]
// also: ~async function aw\u0061it(){}
// also: ~async function*aw\u0061it(){}
// also: delete async function aw\u0061it(){}
// also: delete async function*aw\u0061it(){}
// also in a module: a(function await(){})
// also in a module: a(function*await(){})
// also in a module: a+function await(){}
// also in a module: a+function*await(){}
// also in a module: a=>function await(){}
// also in a module: a=>function*await(){}
// also in a module: a=function await(){}
// also in a module: a=function*await(){}
// also in a module: a?function await(){}:a
// also in a module: a?function*await(){}:a
// also in a module: delete function await(){}
// also in a module: delete function*await(){}
// also in a module: !function await(){}
// also in a module: !function*await(){}
// also in a module: (function await(){})
// also in a module: (function*await(){})
// also in a module: +function await(){}
// also in a module: +function*await(){}
// also in a module: -function await(){}
// also in a module: -function*await(){}
// also in a module: [function await(){}]
// also in a module: [function*await(){}]
// also in a module: ~function await(){}
// also in a module: ~function*await(){}
// also in a module: (function aw\u0061it(){})
// also in a module: new function await(){}
// also in a module: new function*await(){}
// also in a module: typeof function await(){}
// also in a module: typeof function*await(){}
// also in a module: void function await(){}
// also in a module: void function*await(){}
// also in strict code: a(async function aw\u0061it(){})
// also in strict code: a(async function*aw\u0061it(){})
// also in strict code: a+async function aw\u0061it(){}
// also in strict code: a+async function*aw\u0061it(){}
// also in strict code: a=>async function aw\u0061it(){}
// also in strict code: a=>async function*aw\u0061it(){}
// also in strict code: a=async function aw\u0061it(){}
// also in strict code: a=async function*aw\u0061it(){}
// also in strict code: a?async function aw\u0061it(){}:a
// also in strict code: a?async function*aw\u0061it(){}:a
// also in strict code: !async function aw\u0061it(){}
// also in strict code: !async function*aw\u0061it(){}
// also in strict code: (async function aw\u0061it(){})
// also in strict code: (async function*aw\u0061it(){})
// also in strict code: +async function aw\u0061it(){}
// also in strict code: +async function*aw\u0061it(){}
// also in strict code: -async function aw\u0061it(){}
// also in strict code: -async function*aw\u0061it(){}
// also in strict code: [async function aw\u0061it(){}]
// also in strict code: [async function*aw\u0061it(){}]
// also in strict code: ~async function aw\u0061it(){}
// also in strict code: ~async function*aw\u0061it(){}
// also in strict code: delete async function aw\u0061it(){}
// also in strict code: delete async function*aw\u0061it(){}
// also in strict code: new async function aw\u0061it(){}
// also in strict code: new async function*aw\u0061it(){}
// also in strict code: throw async function aw\u0061it(){}
// also in strict code: throw async function*aw\u0061it(){}
// also in strict code: typeof async function aw\u0061it(){}
// also in strict code: typeof async function*aw\u0061it(){}
// also in strict code: void async function aw\u0061it(){}
// also in strict code: void async function*aw\u0061it(){}
// also: new async function aw\u0061it(){}
// also: new async function*aw\u0061it(){}
// also: throw async function aw\u0061it(){}
// also: throw async function*aw\u0061it(){}
// also: typeof async function aw\u0061it(){}
// also: typeof async function*aw\u0061it(){}
// also: void async function aw\u0061it(){}
// also: void async function*aw\u0061it(){}
// beside: (function*yield(){})
// beside: (async function await(){})
// beside: (function yi\u0065ld(){})
// beside in a module: function await(){}
(function* yi\u0065ld() {});
/* v8, spidermonkey, test262:
is no program
javascriptcore:
is a program
*/
