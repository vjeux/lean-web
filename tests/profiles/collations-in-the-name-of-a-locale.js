// not yet: v8
// The locale that `resolvedOptions` names, with a collation that an option asks for (ECMA-402 §9.2.7). It has the keys of the tag alone, and no key for an option. V8 puts a collation there.
const found = (locale, collation) => { const own = new Intl.Collator(locale, { collation }).resolvedOptions(); return `${own.locale} ${own.collation}`; };
log(found('de', 'phonebk'), found('de-u-co-eor', 'phonebk'), found('zh', 'stroke'), found('zh', 'pinyin'), found('de', 'pinyin'), found('de-u-kn', 'eor'));
/* v8:
"de-u-co-phonebk phonebk" "de phonebk" "zh-u-co-stroke stroke" "zh-u-co-pinyin pinyin" "de default" "de-u-co-eor-kn eor"
spidermonkey, javascriptcore, test262:
"de phonebk" "de phonebk" "zh stroke" "zh pinyin" "de default" "de-u-kn eor"
*/
