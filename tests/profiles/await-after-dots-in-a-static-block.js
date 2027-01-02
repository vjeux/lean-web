// parse
// not yet: spidermonkey, javascriptcore
// In a static block `await` is no name, also in the head of an arrow function (§15.7, §13.1.1). SpiderMonkey and JavaScriptCore take it after `...`.
// also: class C{static{(a,...await)=>1}}
// also: class C{static{(...aw\u0061it)=>1}}
// also: class a{static{switch(a){case(...await)=>a:}}}
// also: class a{static{switch(a){case a:(...await)=>a}}}
// also: class a{static{a((...await)=>a)}}
// also: class a{static{a=(...await)=>a}}
// also: class a{static{(a,...await)=>a}}
// also in strict code: class C{static{(...await)=>1}}
// also in strict code: class a{static{switch(a){case(...await)=>a:}}}
// also in strict code: class a{static{switch(a){case a:(...await)=>a}}}
// also in strict code: class a{static{a((...await)=>a)}}
// also in strict code: class a{static{a=(...await)=>a}}
// also in strict code: class a{static{(a,...await)=>a}}
// beside: class C{static{(a,...b)=>1}}
// beside: class C{static{(await)=>1}}
// beside: (...await)=>1
// beside: class a{static{()=>{(...await)=>a}}}
class C { static { (...await) => 1; } }
/* v8, test262:
is no program
spidermonkey, javascriptcore:
is a program
*/
