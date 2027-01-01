// Half a surrogate pair in a string that is compared (ECMA-402 §10.3.3.2). UTS #10, §10.1.1, lets an implementation take it for U+FFFD or for a code point that is not assigned, whose weight is made from its number. SpiderMonkey does the first, so any two of
// them are equal, and equal to U+FFFD.
const { compare } = new Intl.Collator('en');
log(compare('\uD800', '\uDC00'), compare('\uD800', '\uFFFD'), compare('\uD800', 'a'), compare('\uD800', '\u{1F600}'), compare('a\uDC00', 'a\uD800b'));
/* v8, javascriptcore, test262:
-1 -1 1 1 1
spidermonkey:
0 0 1 1 -1
*/
