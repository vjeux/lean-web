// not yet: v8, javascriptcore
// The collations of a locale that Intl.Collator doesn't have (ECMA-402 §15.5.6, CollationsOfLocale). They are those of the default locale then. V8 and JavaScriptCore have the ones of Chinese for Cantonese, as the locale data say of it, though Intl.Collator sorts it as English.
for (const tag of ['yue', 'yue-Hans', 'zh', 'ak', 'vo']) log(tag, new Intl.Locale(tag).getCollations().join(), Intl.Collator.supportedLocalesOf(tag).length, new Intl.Collator(tag).resolvedOptions().locale);
/* v8, javascriptcore:
"yue" "emoji,eor,pinyin,stroke,unihan,zhuyin" 0 "en-US"
"yue-Hans" "emoji,eor,pinyin,stroke,unihan,zhuyin" 0 "en-US"
"zh" "emoji,eor,pinyin,stroke,unihan,zhuyin" 1 "zh"
"ak" "emoji,eor" 0 "en-US"
"vo" "emoji,eor" 0 "en-US"
spidermonkey, test262:
"yue" "emoji,eor" 0 "en-US"
"yue-Hans" "emoji,eor" 0 "en-US"
"zh" "emoji,eor,pinyin,stroke,unihan,zhuyin" 1 "zh"
"ak" "emoji,eor" 0 "en-US"
"vo" "emoji,eor" 0 "en-US"
*/
