// The name of a language with a region or a script of which the locale data have no name (ECMA-402 §12.3.3): there is none for the whole, and with the fallback "code" the code stands for all of it. V8 puts the code in the place of the part that has no name.
const name = (locale, code, fallback) => String(new Intl.DisplayNames(locale, { type: 'language', languageDisplay: 'standard', fallback }).of(code));
for (const [locale, code] of [['agq', 'sw-CG'], ['en', 'en-QQ'], ['en', 'qqq-US'], ['en', 'qqq'], ['en', 'de-Abcd-AT'], ['en', 'und'], ['en', 'und-RU'],
  // For ICU, which all three engines have, two variants are one that has no name.
  ['en', 'sl-rozaj'], ['en', 'sl-rozaj-1994'], ['en', 'de-AT-1996-posix'], ['en', 'de-foobar']]) log(locale, code, name(locale, code, 'code'), name(locale, code, 'none'));
/* v8:
"agq" "sw-CG" "sw (Kuŋgù)" "undefined"
"en" "en-QQ" "English (QQ)" "undefined"
"en" "qqq-US" "qqq (United States)" "undefined"
"en" "qqq" "qqq" "undefined"
"en" "de-Abcd-AT" "German (Abcd, Austria)" "undefined"
"en" "und" "root" "undefined"
"en" "und-RU" "root (Russia)" "undefined"
"en" "sl-rozaj" "Slovenian (Resian)" "Slovenian (Resian)"
"en" "sl-rozaj-1994" "Slovenian (1994_ROZAJ)" "undefined"
"en" "de-AT-1996-posix" "German (Austria, 1996_POSIX)" "undefined"
"en" "de-foobar" "German (FOOBAR)" "undefined"
spidermonkey, javascriptcore, test262:
"agq" "sw-CG" "sw-CG" "undefined"
"en" "en-QQ" "en-QQ" "undefined"
"en" "qqq-US" "qqq-US" "undefined"
"en" "qqq" "qqq" "undefined"
"en" "de-Abcd-AT" "de-Abcd-AT" "undefined"
"en" "und" "und" "undefined"
"en" "und-RU" "und-RU" "undefined"
"en" "sl-rozaj" "Slovenian (Resian)" "Slovenian (Resian)"
"en" "sl-rozaj-1994" "sl-1994-rozaj" "undefined"
"en" "de-AT-1996-posix" "de-AT-1996-posix" "undefined"
"en" "de-foobar" "de-foobar" "undefined"
*/
