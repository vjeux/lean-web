// not yet: v8
// The name of a language with a region or a script of which the locale data have no name (ECMA-402 §12.3.3): there is none for the whole, and with the fallback "code" the code stands for all of it. V8 puts the code in the place of the part that has no name.
const name = (locale, code, fallback) => String(new Intl.DisplayNames(locale, { type: 'language', languageDisplay: 'standard', fallback }).of(code));
for (const [locale, code] of [['agq', 'sw-CG'], ['en', 'en-QQ'], ['en', 'qqq-US'], ['en', 'qqq'], ['en', 'de-Abcd-AT']]) log(locale, code, name(locale, code, 'code'), name(locale, code, 'none'));
/* v8:
"agq" "sw-CG" "sw (Kuŋgù)" "undefined"
"en" "en-QQ" "English (QQ)" "undefined"
"en" "qqq-US" "qqq (United States)" "undefined"
"en" "qqq" "qqq" "undefined"
"en" "de-Abcd-AT" "German (Abcd, Austria)" "undefined"
spidermonkey, javascriptcore, test262:
"agq" "sw-CG" "sw-CG" "undefined"
"en" "en-QQ" "en-QQ" "undefined"
"en" "qqq-US" "qqq-US" "undefined"
"en" "qqq" "qqq" "undefined"
"en" "de-Abcd-AT" "de-Abcd-AT" "undefined"
*/
