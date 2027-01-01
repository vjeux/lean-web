// not yet: v8
// Which pairs a sort asks its comparator about is the implementation's own (§23.1.3.30.1). In V8 `toSorted` asks about others than `sort` when there are fewer than 8 values: `sort` only inserts them, one by one, and
// `toSorted` looks first for what is in order already, as both do for more values. Here `toSorted` asks about the same pairs as `sort`.
const asked = (method, values) => {
  const pairs = [];
  Array.prototype[method].call([...values], (a, b) => { pairs.push(`${a},${b}`); return a - b; });
  return pairs.join(' ');
};
for (const values of [[2, 1], [1, 2, 3], [3, 2, 1], [2, 3, 1], [3, 1, 2, 5, 4], [7, 6, 5, 4, 3, 2, 1], [3, 1, 2, 5, 4, 9, 7, 8]]) {
  log(values.length, ...values, asked('sort', values) === asked('toSorted', values));
}
/* v8:
2 2 1 true
3 1 2 3 true
3 3 2 1 false
3 2 3 1 false
5 3 1 2 5 4 false
7 7 6 5 4 3 2 1 false
8 3 1 2 5 4 9 7 8 true
spidermonkey, javascriptcore, test262:
2 2 1 true
3 1 2 3 true
3 3 2 1 true
3 2 3 1 true
5 3 1 2 5 4 true
7 7 6 5 4 3 2 1 true
8 3 1 2 5 4 9 7 8 true
*/
