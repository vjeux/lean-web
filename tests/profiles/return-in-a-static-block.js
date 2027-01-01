// mode: strict
// parse
// not yet: v8
// A static block has no `return`, for its statements are parsed without the parameter Return (§15.7). V8 takes one when a field without `static` stands somewhere in front of it in the class.
// also: class a{a;static{return 1}}
// also: class a{a=1;static{return}}
// also: class a{#a;static{return}}
// also: class a{[a];static{return}}
// also: class a{a⏎static{return}}
// also: class a{a;b(){}static{return}}
// also: class a{a;static{if(a)return}}
// also: class a{a;static{}static{return}}
// also: (class{a;static{return}})
// beside: class a{static{return}}
// beside: class a{static a;static{return}}
// beside: class a{a(){}static{return}}
// beside: class a{static{return}a}
// beside: class a{[a](){}static{return}}
// beside: class a{a;static{break}}
// beside: class a{a;static{()=>{return}}}
// beside: class a{a;static{yield}}
class A {
  a;
  static { return; }
}
/* v8:
is a program
spidermonkey, javascriptcore, test262:
is no program
*/
