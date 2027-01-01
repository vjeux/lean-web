// The root has two types of collations beside its own order, and every locale has both from there: `emoji`, with pictures in the order of Unicode's list in front of the currencies, and `eor`, the European ordering rules (UTS #35 Part 5, `#Collation_Types`).
// SpiderMonkey has their names, and sorts by the order of the root then.
const sort = (collation, texts) => [...texts].sort(new Intl.Collator('sv', { collation }).compare).join('');
for (const collation of ['emoji', 'eor']) log(new Intl.Collator('sv', { collation }).resolvedOptions().collation, sort(collation, '😀🍕1😃+$'), sort(collation, 'zåaʻ+'));
/* v8, javascriptcore, test262:
"emoji" "+😀😃🍕$1" "+aåʻz"
"eor" "+🍕😀😃$1" "ʻ+aåz"
spidermonkey:
"emoji" "+🍕😀😃$1" "+aåʻz"
"eor" "+🍕😀😃$1" "+aåʻz"
*/
