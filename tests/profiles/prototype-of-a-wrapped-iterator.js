// not yet: javascriptcore
// `Iterator.from` wraps an iterator that does not inherit from %Iterator.prototype%, and the prototype of these wrappers has `next` and `return` and nothing else (§27.1.3.2.2.1). In JavaScriptCore it has a
// %Symbol.toStringTag% of its own, too; the same text comes by inheritance everywhere.
const prototype = Object.getPrototypeOf(Iterator.from({ next() { return { done: true }; } }));
log(Reflect.ownKeys(prototype).map(String).join(' '), prototype[Symbol.toStringTag]);
// %Iterator.prototype% has a setter for it, which defines the property on the object (§27.1.4.14.2). JavaScriptCore's own one is read-only.
const set = (object) => { let said = 'set'; try { object[Symbol.toStringTag] = 'mine'; } catch (error) { said = error.name; } log(said, Object.hasOwn(object, Symbol.toStringTag), object[Symbol.toStringTag]); };
const setStrictly = (object) => { 'use strict'; let said = 'set'; try { object[Symbol.toStringTag] = 'mine'; } catch (error) { said = error.name; } log(said, Object.hasOwn(object, Symbol.toStringTag), object[Symbol.toStringTag]); };
const wrapper = () => Iterator.from({ next() { return { done: true }; } });
set(wrapper());
setStrictly(wrapper());
set(Object.create(wrapper()));
set({ __proto__: Iterator.prototype });
// Without its own one it does as the others do.
log(delete prototype[Symbol.toStringTag]);
set(wrapper());
/* v8, spidermonkey, test262:
"next return" "Iterator"
"set" true "mine"
"set" true "mine"
"set" true "mine"
"set" true "mine"
true
"set" true "mine"
javascriptcore:
"next return Symbol(Symbol.toStringTag)" "Iterator"
"set" false "Iterator"
"TypeError" false "Iterator"
"set" false "Iterator"
"set" true "mine"
true
"set" true "mine"
*/
