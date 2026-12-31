// not yet: javascriptcore
// `super.a` asks for *this* first, and before `super()` has returned that is a ReferenceError (§13.3.7.1, §9.1.1.3.3); after it, it is a property of the parent's prototype. JavaScriptCore throws a TypeError for both
// when the class extends a Proxy, or inherits from one, in its constructor and in an arrow function there; not in its other methods.
const thrown = (parent) => {
  class A extends parent { constructor() { super(super.a); } }
  try { new A(); } catch (error) { return error.name; }
};
const after = (parent) => {
  const said = [], arrow = (of) => { try { said.push(of()); } catch (error) { said.push(error.name); } };
  class A extends parent { constructor() { super(); arrow(() => super.name); try { said.push(super.name); } catch (error) { said.push(error.name); } } get other() { return super.name; } }
  said.push(new A().other);
  return said;
};
class B { get name() { return 'B'; } }
const P = new Proxy(B, {});
log(thrown(B), thrown(P), thrown(new Proxy(P, {})));
log(...after(B)); log(...after(P)); log(...after(class extends P { })); log(...after(Object.setPrototypeOf(class { }, P)));
/* v8, spidermonkey, test262:
"ReferenceError" "ReferenceError" "ReferenceError"
"B" "B" "B"
"B" "B" "B"
"B" "B" "B"
undefined undefined undefined
javascriptcore:
"ReferenceError" "TypeError" "TypeError"
"B" "B" "B"
"TypeError" "TypeError" "B"
"TypeError" "TypeError" "B"
"TypeError" "TypeError" undefined
*/
