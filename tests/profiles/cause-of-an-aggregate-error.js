// mode: strict
// not yet: javascriptcore
// The error of Promise.any has no `cause` (§27.2.4.3.1). In JavaScriptCore it has one that is undefined, and an error that is made with it as the options takes that over (§20.5.8.1).
Promise.any([]).catch((error) => log(Object.hasOwn(error, 'cause'), Object.hasOwn(new TypeError('', error), 'cause')));
log(Object.hasOwn(new AggregateError([]), 'cause'), Object.hasOwn(new AggregateError([], '', {}), 'cause'), Object.hasOwn(new TypeError('', { cause: undefined }), 'cause'));
/* v8, spidermonkey, test262:
false false true
false false
javascriptcore:
false false true
true true
*/
