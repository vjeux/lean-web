// mode: strict
// not yet: v8, spidermonkey
// `join` converts the elements one after the other (§23.1.3.18), and the first one that cannot be a String ends it. SpiderMonkey looks at the length first: when the separators alone make a String that is too
// long, it throws an InternalError and asks for no element. Without a separator it asks. V8 throws a TypeError for a length that no array can have.
const first = (length, separator, make = (own) => own) => {
  const array = [{ toString() { throw 'the first element'; } }];
  const own = length < 2 ** 32 ? Object.assign(array, { length }) : { length, 0: array[0] };
  try { return Array.prototype.join.call(make(own), separator); } catch (error) { return error.name ?? error; }
};
log(first(2, ','), first(2 ** 32 - 1, ','), first(2 ** 30, ',,'), first(2 ** 32 - 1, ''));
log(first(2 ** 32 - 1, ',', (own) => new Proxy(own, {})), first(2 ** 53 - 1, ','), first(2 ** 53 - 1, ''));
/* v8:
"the first element" "the first element" "the first element" "the first element"
"the first element" "TypeError" "TypeError"
spidermonkey:
"the first element" "InternalError" "InternalError" "the first element"
"InternalError" "InternalError" "the first element"
javascriptcore, test262:
"the first element" "the first element" "the first element" "the first element"
"the first element" "the first element" "the first element"
*/
