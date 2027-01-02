// not yet: v8
// What is spread is read in the order of its keys, and that has the names in front of the symbols, whenever each was made (§7.3.26, §10.1.11.1). In V8 a literal that begins with a spread reads an object in
// the order in which its properties were made, as long as it keeps them in a list: so a getter for a symbol is asked before one for a name that came later. A spread behind something else, the rest of a
// pattern and `Object.assign` do as the standard says.
const a = Symbol('a symbol');
let asked;
const made = (...keys) => {
  const object = {};
  for (const key of keys) Object.defineProperty(object, key, { get() { asked.push(key.description ?? key); }, enumerable: true, configurable: true });
  return object;
};
const shown = (name, body) => { asked = []; body(); log(name, asked.join(', ')); };
const both = made(a, 'a name');
shown('a spread', () => ({ ...both }));
shown('a property behind it', () => ({ ...both, b: 1 }));
shown('two spreads', () => ({ ...both, ...both }));
shown('a symbol between two names', () => ({ ...made('b', a, 'c') }));
shown('an index', () => ({ ...made(a, '1') }));
shown('a property in front of it', () => ({ b: 1, ...both }));
shown('a prototype in front of it', () => ({ __proto__: null, ...both }));
shown('the rest', () => { const { ...rest } = both; });
shown('Object.assign', () => Object.assign({}, both));
const table = made('gone', a, 'a name');
delete table.gone;
shown('behind a delete', () => ({ ...table }));
const copy = { ...{ get [a]() { this.b = 2; }, b: 1 } };
log('a getter that writes', copy.b);
/* v8:
"a spread" "a symbol, a name"
"a property behind it" "a symbol, a name"
"two spreads" "a symbol, a name, a name, a symbol"
"a symbol between two names" "b, a symbol, c"
"an index" "1, a symbol"
"a property in front of it" "a name, a symbol"
"a prototype in front of it" "a name, a symbol"
"the rest" "a name, a symbol"
"Object.assign" "a name, a symbol"
"behind a delete" "a name, a symbol"
"a getter that writes" 1
spidermonkey, javascriptcore, test262:
"a spread" "a name, a symbol"
"a property behind it" "a name, a symbol"
"two spreads" "a name, a symbol, a name, a symbol"
"a symbol between two names" "b, c, a symbol"
"an index" "1, a symbol"
"a property in front of it" "a name, a symbol"
"a prototype in front of it" "a name, a symbol"
"the rest" "a name, a symbol"
"Object.assign" "a name, a symbol"
"behind a delete" "a name, a symbol"
"a getter that writes" 1
*/
