// not yet: javascriptcore
// `apply` looks first whether it can call its *this* value, and then reads the list of arguments (§20.2.3.1). JavaScriptCore reads the list first. `Reflect.apply` and `Reflect.construct` look first in all three
// (§28.1.1, §28.1.2), and what can be called and refuses that, a class, has read the list everywhere.
const seen = [];
const list = new Proxy({}, { get(target, key) { seen.push(key); return key === 'length' ? 1 : undefined; } });
const all = {
  'apply of 5': () => Function.prototype.apply.call(5, 0, list), 'apply of an object that inherits from a function': () => Object.create(() => 0).apply(0, list), 'Reflect.apply of 5': () => Reflect.apply(5, 0, list),
  'Reflect.construct of 5': () => Reflect.construct(5, list), 'apply of a class': () => (class { }).apply(0, list),
};
for (const [label, run] of Object.entries(all)) {
  seen.length = 0;
  try { run(); } catch (error) { log(label, ...seen, error.name); }
}
/* v8, spidermonkey, test262:
"apply of 5" "TypeError"
"apply of an object that inherits from a function" "TypeError"
"Reflect.apply of 5" "TypeError"
"Reflect.construct of 5" "TypeError"
"apply of a class" "length" "0" "TypeError"
javascriptcore:
"apply of 5" "length" "0" "TypeError"
"apply of an object that inherits from a function" "length" "0" "TypeError"
"Reflect.apply of 5" "TypeError"
"Reflect.construct of 5" "TypeError"
"apply of a class" "length" "0" "TypeError"
*/
