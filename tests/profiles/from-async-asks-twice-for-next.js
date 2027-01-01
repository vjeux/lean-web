// not yet: v8
// `Array.fromAsync` asks an iterator for its `next` once (§7.4.3, §23.1.2.2). V8 asks twice, and goes on with the second answer.
const of = (key) => {
  let times = 0;
  const steps = (left) => ({ done: left === 0, value: left });
  const iterator = { get next() { times += 1; let left = times; return () => (key === Symbol.iterator ? steps(left--) : Promise.resolve(steps(left--))); } };
  return [{ [key]: () => iterator }, () => times];
};
for (const [label, key] of [['an iterator', Symbol.iterator], ['an async iterator', Symbol.asyncIterator]]) {
  const [values, asked] = of(key);
  Array.fromAsync(values).then((all) => log(label, asked(), all));
}
/* v8:
"an async iterator" 1 array{ 0: 1 length-e-c: 1 }
"an iterator" 2 array{ 0: 2 1: 1 length-e-c: 2 }
spidermonkey, javascriptcore, test262:
"an async iterator" 1 array{ 0: 1 length-e-c: 1 }
"an iterator" 1 array{ 0: 1 length-e-c: 1 }
*/
