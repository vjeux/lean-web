// not yet: v8, spidermonkey, javascriptcore
// When the loop of a `for-in` changes the prototype of the object, adds a key, takes one away or makes it not enumerable, what it gives from then on is open, within the rules of §14.7.5.9. The semantics asks each
// object when it gets there, as the standard's example does. A key that is not enumerable any more, or is hidden by one, is left out by JavaScriptCore and not by V8. One rule stays: a property that is deleted before
// its turn is ignored. SpiderMonkey keeps it for a key of the object, and gives one of a prototype all the same (`a key less`), against the text.
const keys = (object, change) => {
  const seen = [];
  for (const key in object) {
    seen.push(key);
    if (seen.length === 1) change();
  }
  return seen.join();
};
const other = { other: 1 };
const make = () => ({ __proto__: { inherited: 1 }, own: 1, last: 1 });
{ const o = make(); log('another one', keys(o, () => Object.setPrototypeOf(o, other))); }
{ const o = make(); log('none', keys(o, () => Object.setPrototypeOf(o, null))); }
{ const o = { __proto__: null, own: 1, last: 1 }; log('one for none', keys(o, () => Object.setPrototypeOf(o, other))); }
{ const o = make(); log('that of the prototype', keys(o, () => Object.setPrototypeOf(Object.getPrototypeOf(o), other))); }
{ const o = make(); log('a key less', keys(o, () => { delete Object.getPrototypeOf(o).inherited; })); }
{ const o = make(); log('a key more', keys(o, () => { Object.getPrototypeOf(o).late = 1; })); }
{ const o = make(); log('an own key more', keys(o, () => { o.late = 1; })); }
{ const o = make(); log('an own key less', keys(o, () => { delete o.last; })); }
{ const o = make(); log('an own key less, and there again', keys(o, () => { delete o.last; o.last = 2; })); }
{ const o = make(); log('an own key that is not enumerable any more', keys(o, () => Object.defineProperty(o, 'last', { enumerable: false }))); }
{ const o = make(); log('one that hides the key of the prototype', keys(o, () => Object.defineProperty(o, 'inherited', { value: 1, configurable: true }))); }
/* v8:
"another one" "own,last"
"none" "own,last"
"one for none" "own,last"
"that of the prototype" "own,last,inherited"
"a key less" "own,last"
"a key more" "own,last,inherited"
"an own key more" "own,last,inherited"
"an own key less" "own,inherited"
"an own key less, and there again" "own,last,inherited"
"an own key that is not enumerable any more" "own,last,inherited"
"one that hides the key of the prototype" "own,last,inherited"
spidermonkey:
"another one" "own,last,inherited"
"none" "own,last,inherited"
"one for none" "own,last"
"that of the prototype" "own,last,inherited"
"a key less" "own,last,inherited"
"a key more" "own,last,inherited"
"an own key more" "own,last,inherited"
"an own key less" "own,inherited"
"an own key less, and there again" "own,inherited"
"an own key that is not enumerable any more" "own,last,inherited"
"one that hides the key of the prototype" "own,last,inherited"
javascriptcore:
"another one" "own,last"
"none" "own,last"
"one for none" "own,last"
"that of the prototype" "own,last,inherited"
"a key less" "own,last"
"a key more" "own,last,inherited"
"an own key more" "own,last,inherited"
"an own key less" "own,inherited"
"an own key less, and there again" "own,last,inherited"
"an own key that is not enumerable any more" "own,inherited"
"one that hides the key of the prototype" "own,last"
test262:
"another one" "own,last,other"
"none" "own,last"
"one for none" "own,last,other"
"that of the prototype" "own,last,inherited,other"
"a key less" "own,last"
"a key more" "own,last,inherited,late"
"an own key more" "own,last,inherited"
"an own key less" "own,inherited"
"an own key less, and there again" "own,last,inherited"
"an own key that is not enumerable any more" "own,inherited"
"one that hides the key of the prototype" "own,last,inherited"
*/
