// not yet: javascriptcore
// An iterator whose `value` throws is not closed by a pattern (§7.4.10, §8.6.2, §13.15.5.5). JavaScriptCore closes it where the element goes into a pattern of its own or into a property, and not where it goes into a name.
const fails = { done: false, get value() { throw 'mine'; } };
const all = {
  'a name': (values) => { const [a] = values; }, 'a name with a default': (values) => { const [a = 1] = values; }, 'the rest': (values) => { const [...a] = values; },
  'an object': (values) => { const [{ a }] = values; }, 'an array': (values) => { const [[a]] = values; }, 'a property': (values) => { const o = {}; [o.a] = values; },
  'an object of a loop': (values) => { for (const { a } of values); },
};
for (const [label, into] of Object.entries(all)) {
  const asked = [];
  try { into({ [Symbol.iterator]: () => ({ next: () => fails, get return() { asked.push('return'); return undefined; } }) }); } catch (error) { asked.push(error); }
  log(label, ...asked);
}
/* v8, spidermonkey, test262:
"a name" "mine"
"a name with a default" "mine"
"the rest" "mine"
"an object" "mine"
"an array" "mine"
"a property" "mine"
"an object of a loop" "mine"
javascriptcore:
"a name" "mine"
"a name with a default" "mine"
"the rest" "mine"
"an object" "return" "mine"
"an array" "return" "mine"
"a property" "return" "mine"
"an object of a loop" "mine"
*/
