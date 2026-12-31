// How ICU, and with it every engine, finds some patterns of Unicode's locale data otherwise than UTS #35 says (DIFFERENCES.md): per cent as a unit is a percentage, the hours of a duration have one digit in every language, what joins a
// date and a time is one entry for all lengths, and a calendar that a locale has nothing of has the times of `root`. A hyphen in a compact name is the sign of a number, and parts the name in two.
const spaces = (text) => text.replace(/[\u00A0\u202F\u2009]/g, '_').replace(/[\u200E\u200F]/g, '^');
for (const [locale, value] of [['yrl', -99e6], ['yrl-VE', 1e6], ['my', 12345678]]) log(locale, new Intl.NumberFormat(locale, { notation: 'compact', compactDisplay: 'long' }).format(value));
const percent = (locale, options) => spaces(new Intl.NumberFormat(locale, { style: 'unit', unit: 'percent', ...options }).format(-12.5));
for (const locale of ['de', 'tr', 'eu', 'ar']) log(locale, percent(locale), percent(locale, { unitDisplay: 'narrow' }), percent(locale, { unitDisplay: 'long' }), percent(locale, { notation: 'compact' }));
log(spaces(new Intl.NumberFormat('en', { style: 'unit', unit: 'percent' }).formatRange(3, 5)), JSON.stringify(new Intl.NumberFormat('tr', { style: 'unit', unit: 'percent' }).formatToParts(-3)));
for (const locale of ['af', 'be', 'lt', 'de']) log(locale, ...['long', 'digital'].map((style) => spaces(new Intl.DurationFormat(locale, { style }).format({ days: 4, hours: 5, minutes: 6, seconds: 7 }))));
const date = (locale, calendar, dateStyle) => spaces(new Intl.DateTimeFormat(locale, { calendar, dateStyle, timeStyle: 'full', timeZone: 'UTC' }).format(1e12));
for (const [locale, calendar] of [['ak', 'indian'], ['be', 'chinese'], ['be', 'gregory'], ['bg', 'dangi'], ['bg', 'indian']]) log(locale, calendar, date(locale, calendar, 'long'), date(locale, calendar, 'medium'));
/* v8, spidermonkey, javascriptcore:
"yrl" "-99 miliãu-ita"
"yrl-VE" "1 millón-ita"
"my" "၁.၂ ကုဋေ"
"de" "-12,5_%" "-12,5_%" "-12,5 Prozent" "-13 %"
"tr" "-%12,5" "-%12,5" "yüzde -12,5" "%-13"
"eu" "−%_12,5" "−%_12,5" "ehuneko −12,5" "% −13"
"ar" "^-12.5^%^" "^-12.5^%^" "^-12.5 بالمائة" "^-13٪"
"3% – 5%" "[{\"type\":\"minusSign\",\"value\":\"-\"},{\"type\":\"unit\",\"value\":\"%\"},{\"type\":\"integer\",\"value\":\"3\"}]"
"af" "4 dae, 5 uur, 6 minute, 7 sekondes" "4 dae, 5:06:07"
"be" "4 сутак 5 гадзін 6 хвілін 7 секунд" "4 сут 5:06:07"
"lt" "4 dienos 5 valandos 6 minutės ir 7 sekundės" "4 d. 5:06:07"
"de" "4 Tage, 5 Stunden, 6 Minuten und 7 Sekunden" "4 Tg., 5:06:07"
"ak" "indian" "Śaka 1923 Bhadra 18 wɔ 1:46:40 AN Amansan Kɔdinatɛde Berɛ" "Śaka 1923 Bhadra 18, 1:46:40 AN Amansan Kɔdinatɛde Berɛ"
"be" "chinese" "2001(xin-si) M07 22 у 01:46:40 Універсальны каардынаваны час" "2001 7 22, 01:46:40 Універсальны каардынаваны час"
"be" "gregory" "9 верасня 2001 г. у 01:46:40, Універсальны каардынаваны час" "9 вер 2001 г., 01:46:40, Універсальны каардынаваны час"
"bg" "dangi" "2001(xin-si) M07 22 в 01:46:40 Координирано универсално време" "2001 M07 22, 01:46:40 Координирано универсално време"
"bg" "indian" "18 бхада 1923 г. Śaka в 1:46:40 ч. Координирано универсално време" "18.06.1923 г. Śaka, 1:46:40 ч. Координирано универсално време"
test262:
"yrl" "-99 miliãu-ita"
"yrl-VE" "1 millón-ita"
"my" "၁.၂ ကုဋေ"
"de" "-12,5_%" "-12,5_%" "-12,5 Prozent" "-13 %"
"tr" "-%12,5" "-%12,5" "yüzde -12,5" "%-13"
"eu" "−%_12,5" "−%_12,5" "ehuneko −12,5" "% −13"
"ar" "^-12.5^%^" "^-12.5^%^" "^-12.5 بالمائة" "^-13٪"
"3% – 5%" "[{\"type\":\"minusSign\",\"value\":\"-\"},{\"type\":\"unit\",\"value\":\"%\"},{\"type\":\"integer\",\"value\":\"3\"}]"
"af" "4 dae, 5 uur, 6 minute, 7 sekondes" "4 dae, 5:06:07"
"be" "4 сутак 5 гадзін 6 хвілін 7 секунд" "4 сут 5:06:07"
"lt" "4 dienos 5 valandos 6 minutės ir 7 sekundės" "4 d. 5:06:07"
"de" "4 Tage, 5 Stunden, 6 Minuten und 7 Sekunden" "4 Tg., 5:06:07"
"ak" "indian" "Śaka 1923 Bhadra 18 wɔ 1:46:40 AN Amansan Kɔdinatɛde Berɛ" "Śaka 1923 Bhadra 18, 1:46:40 AN Amansan Kɔdinatɛde Berɛ"
"be" "chinese" "2001(xin-si) M07 22 у 01:46:40 Універсальны каардынаваны час" "2001 7 22, 01:46:40 Універсальны каардынаваны час"
"be" "gregory" "9 верасня 2001 г. у 01:46:40, Універсальны каардынаваны час" "9 вер 2001 г., 01:46:40, Універсальны каардынаваны час"
"bg" "dangi" "2001(xin-si) M07 22 в 01:46:40 Координирано универсално време" "2001 M07 22, 01:46:40 Координирано универсално време"
"bg" "indian" "18 бхада 1923 г. Śaka в 1:46:40 ч. Координирано универсално време" "18.06.1923 г. Śaka, 1:46:40 ч. Координирано универсално време"
*/
