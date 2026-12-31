// The name of a language with its script and its region. By UTS #35 Part 2, the algorithm for names of locales, it is that of the longest part that has a name, "Traditional Chinese (Hong Kong ...)" and "Montenegrin (Latin)", and `und` is a
// language with a name. All engines look for a name with one of the two only, and with none where both are there; for `und` they look for that of `root`, which two languages have; and where a short name is asked for, one of the locale's
// parents comes before the locale's own long one (DIFFERENCES.md, "Unicode's locale data as every engine reads them").
const name = (locale, code) => new Intl.DisplayNames(locale, { type: 'language', fallback: 'none' }).of(code);
log(name('en', 'zh-Hant-HK'));
log(name('en', 'sr-Latn-ME'));
log(name('en', 'und-Latn'));
log(name('en', 'zh-Hant'), name('en', 'en-GB'), name('de', 'es-419'), name('en', 'ca-ES-valencia'));
const styles = (locale, type, code) => ['long', 'short', 'narrow'].map((style) => new Intl.DisplayNames(locale, { type, style }).of(code)).join(' / ');
for (const [locale, type, code] of [['sr-Latn-XK', 'region', 'HK'], ['ps-PK', 'region', 'PS'], ['yrl-VE', 'region', 'UN'], ['en-AU', 'language', 'en-US']]) log(locale, code, styles(locale, type, code));
// JavaScriptCore writes the names of languages with a capital where they stand alone (`names-that-stand-alone`).
for (const locale of ['kgp', 'yrl']) log(name(locale, 'und').toLowerCase(), name(locale, 'und-US').toLowerCase());
/* v8, spidermonkey, javascriptcore:
"Chinese (Traditional, Hong Kong SAR China)"
"Serbian (Latin, Montenegro)"
undefined
"Traditional Chinese" "British English" "Spanisch (Lateinamerika)" "Catalan (Spain, Valencian)"
"sr-Latn-XK" "HK" "SAR Hongkong / Hongkong / Hongkong"
"ps-PK" "PS" "فلسطين سيمے / فلسطين / فلسطين"
"yrl-VE" "UN" "Nasan Yepewasuwaitá / ONU / ONU"
"en-AU" "en-US" "United States English / US English / US English"
"haji" "haji (enhtano unĩno)"
"raisi" "raisi (tetãma-ita yepewasú)"
test262:
"Chinese (Traditional, Hong Kong SAR China)"
"Serbian (Latin, Montenegro)"
undefined
"Traditional Chinese" "British English" "Spanisch (Lateinamerika)" "Catalan (Spain, Valencian)"
"sr-Latn-XK" "HK" "SAR Hongkong / Hongkong / Hongkong"
"ps-PK" "PS" "فلسطين سيمے / فلسطين / فلسطين"
"yrl-VE" "UN" "Nasan Yepewasuwaitá / ONU / ONU"
"en-AU" "en-US" "United States English / US English / US English"
"haji" "haji (enhtano unĩno)"
"raisi" "raisi (tetãma-ita yepewasú)"
*/
