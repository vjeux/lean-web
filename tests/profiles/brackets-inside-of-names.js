// Brackets inside of the brackets of a language's name have another form in the locale data since CLDR 48.2 (UTS #35 Part 2, Nested Bracket Replacement). The engines have a rule of their own: those of the kind that the pattern around them has
// become square ones, and others stay, as the wide ones in Cantonese.
const name = (locale, code) => new Intl.DisplayNames(locale, { type: 'language', languageDisplay: 'standard' }).of(code);
log(name('af', 'sw-MM'), name('en', 'sw-MM'), name('ar', 'sw-CC'));
log(name('yue', 'sw-CD'), name('zh-Hant', 'sw-CD'));
/* v8, spidermonkey, javascriptcore:
"Swahili (Mianmar [Birma])" "Swahili (Myanmar [Burma])" "السواحلية (جزر كوكوس [كيلينغ])"
"史瓦希里文 (剛果（金夏沙）)" "史瓦希里文（剛果［金夏沙］）"
test262:
"Swahili (Mianmar [Birma])" "Swahili (Myanmar [Burma])" "السواحلية (جزر كوكوس [كيلينغ])"
"史瓦希里文 (剛果［金夏沙］)" "史瓦希里文（剛果［金夏沙］）"
*/
