// not yet: v8
// The name of the collation that a locale has when nobody asks for one (ECMA-402 §10.1.1). The first value of `co` in the data of a locale has to be *null*, and the collation is "default" then. V8 names it where the locale data say which one it is: `pinyin` for
// Chinese, and `stroke` in traditional characters.
for (const locale of ['zh', 'zh-TW', 'zh-Hant-HK', 'de', 'ja']) log(locale, new Intl.Collator(locale).resolvedOptions().collation, new Intl.Collator(locale, { usage: 'search' }).resolvedOptions().collation);
/* v8:
"zh" "pinyin" "default"
"zh-TW" "stroke" "default"
"zh-Hant-HK" "stroke" "default"
"de" "default" "default"
"ja" "default" "default"
spidermonkey, javascriptcore, test262:
"zh" "default" "default"
"zh-TW" "default" "default"
"zh-Hant-HK" "default" "default"
"de" "default" "default"
"ja" "default" "default"
*/
