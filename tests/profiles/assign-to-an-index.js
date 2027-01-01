// not yet: javascriptcore
// `Object.assign` writes a property as an assignment does: a setter is called, also one that is inherited, and what is read-only refuses. JavaScriptCore defines an index instead when neither is an
// array or a function and the source has no getter: the setter is gone, or hidden when it is inherited, and a property that can't be configured stays as it is without an error.
const seen = [];
const assigned = (target, source) => {
  seen.length = 0;
  let after = 'assigned';
  try { Object.assign(target, source); } catch (error) { after = error.name; }
  return `${after} ${seen.join()} ${Object.keys(target)} ${target[0] ?? target.a}`;
};
for (const key of [0, 'a']) {
  const source = { [key]: 'new' };
  const setter = () => ({ get [key]() { return 'old'; }, set [key](value) { seen.push('setter'); } });
  log(assigned(setter(), source), assigned({ __proto__: setter() }, source), assigned({ get [key]() { return 'old'; } }, source), assigned(Object.freeze({ [key]: 'old' }), source));
  log(assigned({ __proto__: Object.freeze({ [key]: 'old' }) }, source), assigned(Object.defineProperty({}, key, { value: 'old' }), source), assigned(Object.defineProperty({}, key, { value: 'old', configurable: true }), source));
  log(assigned(setter(), { get [key]() { return 'new'; } }), assigned(setter(), key === 0 ? ['new'] : Object.assign([], source)), assigned(Object.assign(() => 1, { b: 1 }), source), assigned(new Proxy({}, { set() { return false; } }), source));
}
/* v8, spidermonkey, test262:
"assigned setter 0 old" "assigned setter  old" "TypeError  0 old" "TypeError  0 old"
"TypeError   old" "TypeError   old" "TypeError   old"
"assigned setter 0 old" "assigned setter 0 old" "assigned  0,b new" "TypeError   undefined"
"assigned setter a old" "assigned setter  old" "TypeError  a old" "TypeError  a old"
"TypeError   old" "TypeError   old" "TypeError   old"
"assigned setter a old" "assigned setter a old" "assigned  b,a new" "TypeError   undefined"
javascriptcore:
"assigned  0 new" "assigned  0 new" "assigned  0 new" "TypeError  0 old"
"assigned  0 new" "assigned   old" "assigned  0 new"
"assigned setter 0 old" "assigned setter 0 old" "assigned  0,b new" "TypeError   undefined"
"assigned setter a old" "assigned setter  old" "TypeError  a old" "TypeError  a old"
"TypeError   old" "TypeError   old" "TypeError   old"
"assigned setter a old" "assigned setter a old" "assigned  b,a new" "TypeError   undefined"
*/
