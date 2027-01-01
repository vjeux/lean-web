// not yet: v8, javascriptcore
// Two strings that are canonically equivalent are equal for Intl.Collator (ECMA-402 §10.3.3.2), and UTS #10 has every text normalized first (§7.1). Lithuanian has rules for a dot above with an accent behind it, as it is written over `i`: the dot is ignored there. V8 and JavaScriptCore
// don't find it where the dot is a part of the letter: U+0227 is `a` with a dot.
const own = new Intl.Collator('lt');
log(own.compare('\u0227\u0301', 'a\u0307\u0301'), own.compare('a\u0307\u0301', '\u00E1'), own.compare('\u0227\u0301', '\u00E1'), '\u0227\u0301'.normalize('NFD') === 'a\u0307\u0301');
/* v8, javascriptcore:
1 0 1 true
spidermonkey, test262:
0 0 0 true
*/
