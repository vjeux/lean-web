// How ICU, and with it every engine, finds the pattern for a range otherwise than UTS #35 says (DIFFERENCES.md, `uts35-as-icu-finds-it`): each line has an input and what the three engines write. By the sentences of Part 4, `#intervalFormats` and
// `#Interval_Format_Algorithm`, each would be another text.
const range = (locale, options, first, last) => new Intl.DateTimeFormat(locale, { timeZone: 'UTC', ...options }).formatRange(first, last).replace(/[\u00A0\u2009\u202F]/g, ' ');
const at = (month, day, hour = 3, minute = 0, second = 0) => Date.UTC(2001, month - 1, day, hour, minute, second);
const time = { hour: 'numeric', minute: 'numeric', hour12: true };
// Another day: whole dates and times, joined as one that stands alone is.
log('whole', range('en', { month: 'long', day: 'numeric', ...time }, at(9, 9), at(9, 10, 6)), range('en', { dateStyle: 'long', timeStyle: 'short' }, at(9, 9), at(9, 10, 6)));
// The same day, and no range of hours, minutes and seconds in the data: the date is there once.
log('once', range('en', { month: 'short', day: 'numeric', ...time, second: 'numeric' }, at(9, 9), at(9, 9, 5)), range('de', { month: 'short', day: 'numeric', minute: 'numeric' }, at(9, 9), at(9, 9, 3, 7)));
// Fields that are others and that nobody asked for.
log('more', range('en', time, at(9, 9), at(9, 10, 6)), range('en', { month: 'short', day: 'numeric' }, at(9, 9), at(9, 9) + 365 * 864e5), range('en', { day: 'numeric' }, at(9, 9), at(10, 9)));
// A period of the day with a name is none of the fields that are compared.
log('noon', range('en', { hour: 'numeric', dayPeriod: 'long', hour12: true }, at(9, 9, 12), at(9, 9, 12, 30)), range('en', { dayPeriod: 'long' }, at(9, 9, 3), at(9, 9, 15)));
// In Persian the first month is written by `L` and the second one by `M`, which ICU takes for two fields.
log('letters', range('fa', { year: 'numeric', month: 'short', calendar: 'persian' }, at(9, 9), at(10, 19)), range('fa', { year: 'numeric', month: 'short', day: 'numeric', calendar: 'persian' }, at(9, 9), at(10, 19)));
// What joins a date and a range of times is the pattern for Gregorian dates of middle length: in Greek that of a long date has a dash.
log('joined', range('el', { month: 'long', day: 'numeric', ...time }, at(9, 9), at(9, 9, 5)));
/* all:
"whole" "September 9 at 3:00 AM – September 10 at 6:00 AM" "September 9, 2001 at 3:00 AM – September 10, 2001 at 6:00 AM"
"once" "Sep 9, 3:00:00 AM – 5:00:00 AM" "9. Sept., 0 – 7"
"more" "9/9/2001, 3:00 AM – 9/10/2001, 6:00 AM" "Sep 9, 2001 – Sep 9, 2002" "9/9 – 10/9"
"noon" "12 noon" "in the morning"
"letters" "شهریور ۱۳۸۰" "۱۸ شهریور تا ۲۷ مهر ۱۳۸۰"
"joined" "9 Σεπτεμβρίου, 3:00–5:00 π.μ."
*/
