// not yet: v8
// Searching with Intl.Collator (ECMA-402 §10.1.1, §10.2.3). The data for it have no other collation to ask for than the one of the locale for searching, in every engine. V8 still keeps the key in the locale, as if it had counted.
const found = (locale, options) => { const own = new Intl.Collator(locale, { usage: 'search', ...options }).resolvedOptions(); return `${own.locale} ${own.collation}`; };
log(found('de-u-co-phonebk'), found('de-u-co-phonebk', { collation: 'eor' }), found('zh-u-co-stroke'), found('de', { collation: 'phonebk' }));
// Where a locale has no rules for searching, those of the root are there, with parts of Korean syllables for each other and alef with its marks as alef (UTS #35 Part 5, `#Root_Collation`). SpiderMonkey sorts by the order of the root then, and has nothing for Korean in any.
const same = (locale, a, b) => new Intl.Collator(locale, { usage: 'search', sensitivity: 'base' }).compare(a, b) === 0;
for (const locale of ['en', 'de', 'ko', 'bs', 'bs-Cyrl']) log(locale, same(locale, '\u1100\u1100', '\u1101'), same(locale, '\u0627', '\u0622'), same(locale, '\u010D', 'c'));
/* v8:
"de-u-co-phonebk default" "de default" "zh-u-co-stroke default" "de default"
"en" true true true
"de" true true true
"ko" true true true
"bs" true true false
"bs-Cyrl" true true false
spidermonkey:
"de default" "de default" "zh default" "de default"
"en" false false true
"de" false true true
"ko" false true true
"bs" false true false
"bs-Cyrl" false false true
javascriptcore, test262:
"de default" "de default" "zh default" "de default"
"en" true true true
"de" true true true
"ko" true true true
"bs" true true false
"bs-Cyrl" true true false
*/
