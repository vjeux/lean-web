// Parts of Korean syllables beside each other, for searching: the collation `searchjl` of the locale data. Which collations there are is left to implementations (ECMA-402 §6.8, §10.2.3, §15.5.6). SpiderMonkey has all the others and not this one.
const own = (options) => new Intl.Collator('ko', options).resolvedOptions().collation;
log(Intl.supportedValuesOf('collation').join(' '));
log(new Intl.Locale('ko').getCollations().join(' '), own({ collation: 'searchjl' }), new Intl.Collator('ko-u-co-searchjl').compare('\u1101', '\u1100\u1100'));
/* v8, javascriptcore, test262:
"compat dict emoji eor phonebk phonetic pinyin searchjl stroke trad unihan zhuyin"
"emoji eor searchjl unihan" "searchjl" 0
spidermonkey:
"compat dict emoji eor phonebk phonetic pinyin stroke trad unihan zhuyin"
"emoji eor unihan" "default" 1
*/
