// mode: strict
// parse
// not yet: v8, spidermonkey, javascriptcore
// Two departures in one text: V8 and SpiderMonkey take no label with the name `arguments` in a static block (arguments-as-a-label), and JavaScriptCore none with a comment behind its name
// (comment-behind-a-label).
// also: class a{static{arguments//⏎:a}}
// also: class a{static{arguments/**/:a}}
// also in sloppy code: class a{static{arguments/**/:a}}
// also in sloppy code: class a{static{arguments//⏎:a}}
// beside: class a{static{b :a}}
// beside: class a{static{b:/**/a}}
class A {
  static {
    arguments /* a comment */ : while (true) break arguments;
  }
}
/* v8, spidermonkey, javascriptcore:
is no program
test262:
is a program
*/
