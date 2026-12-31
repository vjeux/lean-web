// parse
// not yet: v8
// A setter has one parameter, and no comma stands behind it (§15.4, |PropertySetParameterList|). V8 takes one in an object
// literal and in a class.
// also: class a{set a(a,){}}
// also in strict code: ({set a(a,){}})
// also: class a{static set a(a,){}}
// also in strict code: class a{set a(a,){}}
// also in strict code: class a{static set a(a,){}}
// beside: ({ set a(a) {} })
// beside: ({ set a(a,b) {} })
// beside: ({ a(a,) {} })
// beside: ({ set a(,) {} })
// beside: ({ set a(...a,) {} })
({ set a(a,) {} });
/* v8:
is a program
spidermonkey, javascriptcore, test262:
is no program
*/
