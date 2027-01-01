// not yet: spidermonkey
// A setter gives undefined when it is called as a function. SpiderMonkey's setter of `Error.prototype.stack`, which the other two don't have, gives itself.
const { set } = Reflect.getOwnPropertyDescriptor(Error.prototype, 'stack') ?? {};
log(set && set.call({}, 'x') === undefined);
/* v8, javascriptcore:
undefined
spidermonkey:
false
test262:
true
*/
