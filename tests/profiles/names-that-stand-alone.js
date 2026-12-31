// Where the names stand that Intl.DisplayNames gives (ECMA-402 §12.2.3 leaves them to the implementation): alone, or in a sentence. The locale data says which names begin with a capital when they stand alone (UTS #35 Part 2,
// Context Transform Elements), as those of languages do in Czech.
const name = (locale, type, code) => new Intl.DisplayNames(locale, { type }).of(code);
log(name('cs', 'language', 'fr'), name('fr', 'language', 'en'), name('ru', 'language', 'de'), name('sv', 'calendar', 'gregory'), name('en', 'language', 'fr'));
log(name('it', 'script', 'Latn'), name('es', 'region', 'GB'), name('da', 'currency', 'EUR'), name('uk', 'script', 'Cyrl'));
// The locale data ask for a capital in front of these names of currencies, too, and no engine writes one.
log(name('ru', 'currency', 'USD'), name('sv', 'currency', 'XPT'));
/* v8, spidermonkey:
"francouzština" "anglais" "немецкий" "gregoriansk kalender" "French"
"latino" "Reino Unido" "euro" "кирилиця"
"доллар США" "platina"
javascriptcore:
"Francouzština" "anglais" "Немецкий" "gregoriansk kalender" "French"
"latino" "Reino Unido" "euro" "кирилиця"
"доллар США" "platina"
test262:
"francouzština" "anglais" "немецкий" "gregoriansk kalender" "French"
"latino" "Reino Unido" "euro" "кирилиця"
"доллар США" "platina"
*/
