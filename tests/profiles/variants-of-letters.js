// Letters that are a variant of others and no letter with a mark: `æ` beside `ae`, `ſ` beside `s`, `ꝺ` beside `d`. In the order of the locale data a variant is a part of the letter (`FractionalUCA.txt`, UTS #35 Part 5), above the letter itself and below every letter with a mark behind it. In the default
// table of UTS #10 the same letters have a mark behind them. It shows where accents are compared from the end, as in Canadian French, and where a rule puts a letter right behind another one, as `đ` behind `d` in Swedish. All engines have the order of the locale data.
const sort = (locale, ...texts) => texts.sort(new Intl.Collator(locale).compare).join(' ');
log(sort('fr-CA', 'æ', 'aé', 'áe', 'ae'), sort('en', 'æ', 'aé', 'áe', 'ae'), sort('fr-CA', 'sš', 'sſ', 'šs', 'ſs', 'ss'));
log(sort('sv', 'dꝺ', 'dđ', 'dd'), sort('en', 'dꝺ', 'dđ', 'dd'));
/* all:
"ae æ áe aé" "ae aé áe æ" "ss ſs šs sſ sš"
"dd dđ dꝺ" "dd dđ dꝺ"
*/
