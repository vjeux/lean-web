// parse
// not yet: spidermonkey
// After `extends` comes an expression, which can be a regular expression literal (§15.7, §12). SpiderMonkey refuses it, but for one in parentheses.
// The program throws a TypeError if it gets that far.
// also: class a extends /a/.b{}
// also: class a extends/=a/{}
// also: class a extends/|/{}
// also: (class extends/a/{})
// also in strict code: class a extends/a/{}
// also in strict code: class a extends /a/.b{}
// also in strict code: class a extends/=a/{}
// also in strict code: class a extends/|/{}
// beside: class a extends b{}
// beside: class a extends(/a/){}
// beside: class a extends b/c/d{}
class A extends /a/ {}
/* v8, javascriptcore, test262:
is a program
spidermonkey:
is no program
*/
