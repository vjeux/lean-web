// The canonical form of a language with a variant that stands for a region or for another language (UTS #35 Part 1, Annex C; ECMA-402 §6.2.2).
for (const tag of ['sv-aaland', 'no-bokmal', 'no-nynorsk', 'zh-hakka', 'hy-arevela', 'aa-saaho']) log(tag, Intl.getCanonicalLocales(tag)[0]);
log(Intl.NumberFormat.supportedLocalesOf(['en-US-posix', 'en-US-u-va-posix']).join());
/* v8:
"sv-aaland" "sv-AX"
"no-bokmal" "nb"
"no-nynorsk" "nn"
"zh-hakka" "hak"
"hy-arevela" "hy"
"aa-saaho" "ssy"
"en-US-u-va-posix"
spidermonkey, test262:
"sv-aaland" "sv-AX"
"no-bokmal" "nb"
"no-nynorsk" "nn"
"zh-hakka" "hak"
"hy-arevela" "hy"
"aa-saaho" "ssy"
"en-US-posix,en-US-u-va-posix"
javascriptcore:
"sv-aaland" "sv-aaland"
"no-bokmal" "no-bokmal"
"no-nynorsk" "no-nynorsk"
"zh-hakka" "hak"
"hy-arevela" "hy"
"aa-saaho" "aa-saaho"
"en-US-u-va-posix"
*/
