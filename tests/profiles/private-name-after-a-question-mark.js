// parse
// not yet: v8
// An optional chain is no target of an assignment (§13.15.1, §8.6.4). V8 takes one that ends in a private name, and the
// program throws if it gets that far.
// also: class a{#b(){a?.#b=a}}
// also: class a{#b;c(){a?.#b=a}}
// also: class a{#b;c(){a?.#b+=a}}
// also: class a{#b;c(){a?.#b++}}
// also: class a{#b;c(){[a?.#b]=a}}
// also in strict code: class a{#b(){a?.#b=a}}
// also in strict code: class a{#b;c(){a?.#b=a}}
// also in strict code: class a{#b;c(){a?.#b+=a}}
// also in strict code: class a{#b;c(){a?.#b++}}
// also in strict code: class a{#b;c(){[a?.#b]=a}}
// beside: class a{#b;c(){a?.b=a}}
// beside: class a{#b;c(){a.#b=a}}
// beside: class a{#b;c(){a?.#b.d=a}}
// beside: class a{c(){a?.#b=a}}
class A { #b; c() { a?.#b = a; } }
/* v8:
is a program
spidermonkey, javascriptcore, test262:
is no program
*/
