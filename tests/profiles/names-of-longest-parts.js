// The name of a language with its script and its region. By UTS #35 Part 2, the algorithm for names of locales, it is that of the longest part that has a name, "Traditional Chinese (Hong Kong ...)" and "Montenegrin (Latin)", and `und` is a
// language with a name. All engines look for a name with one of the two only, and with none where both are there (DIFFERENCES.md, "Unicode's locale data as every engine reads them").
const name = (locale, code) => new Intl.DisplayNames(locale, { type: 'language', fallback: 'none' }).of(code);
log(name('en', 'zh-Hant-HK'));
log(name('en', 'sr-Latn-ME'));
log(name('en', 'und-Latn'));
log(name('en', 'zh-Hant'), name('en', 'en-GB'), name('de', 'es-419'), name('en', 'ca-ES-valencia'));
/* all:
"Chinese (Traditional, Hong Kong SAR China)"
"Serbian (Latin, Montenegro)"
undefined
"Traditional Chinese" "British English" "Spanisch (Lateinamerika)" "Catalan (Spain, Valencian)"
*/
