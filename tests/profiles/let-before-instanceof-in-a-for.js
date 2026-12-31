// parse
// not yet: spidermonkey
// In code that is not strict `let` can be a name, and the first expression of a `for` can begin with it unless a `[` follows (§14.7.4). SpiderMonkey refuses it before `instanceof`, takes it before every other
// operator that can stand there, and takes `let instanceof a` everywhere else.
// also: for(let⏎instanceof a;;)a
// also: for(let instanceof a,b;;)a
// also: for(let instanceof a?b:c;;)a
// beside: for(let+a;;)a
// beside: for(let&&a;;)a
// beside: for((let)instanceof a;;)a
// beside: for(;let instanceof a;)a
// beside: let instanceof a
// beside: for(let in a)a
for(let instanceof a;;)a
/* v8, javascriptcore, test262:
is a program
spidermonkey:
is no program
*/
