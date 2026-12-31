// parse
// not yet: v8
// Only the word `async` itself cannot stand before the `of` of a loop, for `for (async of` could begin an arrow function (§14.7.5). V8 refuses a property with this name there, too, unless it is written with an
// escape, in brackets or in parentheses, or the loop is one with `await`.
// also: for(a.b.async of a)a
// also: for(this.async of a)a
// also: for(a().async of a)a
// also: for(a[0].async of a)a
// also: for(a.async⏎of a)a
// also in strict code: for(a.async of a)a
// also in a module: for(a.async of a)a
// beside: for((a.async)of a)a
// beside: for(a[""]of a)a
// beside: for(a.async in a)a
// beside: for(a.async.b of a)a
// beside: for(a.\u0061sync of a)a
// beside: for(a.let of a)a
// beside: for(async of a)a
// beside: async()=>{for await(a.async of a)a}
for(a.async of a)a
/* v8:
is no program
spidermonkey, javascriptcore, test262:
is a program
*/
