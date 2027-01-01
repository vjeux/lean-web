// not yet: v8, spidermonkey, javascriptcore
// What can be a list: the parameters of a tag and the payload of an exception (WebAssembly JavaScript Interface §5.7, §5.9) are sequences, so each is an object that has an iterator, and no String is one (Web IDL §3.2.21).
const { Exception, Tag } = WebAssembly;
const made = (f) => { try { return f() instanceof Tag ? "a tag" : "an exception"; } catch (error) { return error.name; } };
const tag = new Tag({ parameters: ["i32"] }), twoOf = [1];
twoOf[Symbol.iterator] = function* () { yield 1; yield 2; };
log(made(() => new Tag({ parameters: new Set(["i32"]) })), made(() => new Exception(tag, new Set([1]))));
log(made(() => new Tag({ parameters: { length: 1, 0: "i32" } })), made(() => new Exception(tag, { length: 1, 0: 1 })));
log(made(() => new Tag({ parameters: "" })), made(() => new Exception(tag, twoOf)));
/* v8:
"TypeError" "TypeError"
"a tag" "an exception"
"TypeError" "an exception"
spidermonkey:
"a tag" "an exception"
"TypeError" "TypeError"
"a tag" "an exception"
javascriptcore:
"a tag" "an exception"
"TypeError" "TypeError"
"TypeError" "TypeError"
test262:
throws ReferenceError
*/
