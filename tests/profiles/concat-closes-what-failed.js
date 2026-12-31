// not yet: v8
// An iterator that fails by itself is not closed (§7.4.10, §27.1.3.2.1): one that throws, that has no `next`, that gives no object, or whose `done` or `value` throws. `Iterator.concat` closes it in V8. `for-of` and
// the other helpers do not, and what is left early is closed once.
const steps = (make, next) => {
  const asked = [];
  const iterator = { [Symbol.iterator]() { return this; }, get next() { asked.push('next'); return next; }, get return() { asked.push('return'); return undefined; } };
  try { for (const value of make(iterator)) break; } catch (error) { asked.push(error.name ?? error); }
  return asked.join();
};
const fails = () => { throw 'mine'; };
const all = { 'next throws': fails, 'no next': undefined, 'next gives a number': () => 5, 'done throws': () => ({ get done() { throw 'mine'; } }), 'value throws': () => ({ get value() { throw 'mine'; } }), 'a value': () => ({ value: 1 }) };
for (const [label, next] of Object.entries(all)) log(label, steps(Iterator.concat, next), steps((one) => Iterator.from(one).map((x) => x), next), steps((one) => one, next));
/* v8:
"next throws" "next,return,mine" "next,mine" "next,mine"
"no next" "next,return,TypeError" "next,TypeError" "next,TypeError"
"next gives a number" "next,return,TypeError" "next,TypeError" "next,TypeError"
"done throws" "next,return,mine" "next,mine" "next,mine"
"value throws" "next,return,mine" "next,mine" "next,mine"
"a value" "next,return" "next,return" "next,return"
spidermonkey, javascriptcore, test262:
"next throws" "next,mine" "next,mine" "next,mine"
"no next" "next,TypeError" "next,TypeError" "next,TypeError"
"next gives a number" "next,TypeError" "next,TypeError" "next,TypeError"
"done throws" "next,mine" "next,mine" "next,mine"
"value throws" "next,mine" "next,mine" "next,mine"
"a value" "next,return" "next,return" "next,return"
*/
