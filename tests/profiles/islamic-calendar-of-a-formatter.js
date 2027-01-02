// The calendar "islamic" does not say which of the Hijri calendars it is, and a formatter takes "islamic-tbla" for it (`sec-createdatetimeformat` of the
// proposal "Intl era and monthCode"). A formatter can have calendars that the table of the proposal does not list. Those of V8 begin a month on the day behind
// a new moon, so that midnight in the east can be in the month before. A date of Temporal must have the calendar of its formatter.
const calendar = (name) => new Intl.DateTimeFormat('en', { calendar: name }).resolvedOptions().calendar;
log(calendar('islamic'), new Intl.DateTimeFormat('ar-SA-u-ca-islamic').resolvedOptions().calendar);
log(calendar('islamic-rgsa'), calendar('islamic-civil'), calendar('islamic-umalqura'));
log(Intl.supportedValuesOf('calendar').filter((name) => name.startsWith('islamic')).join(' '));
const day = (name, time, timeZone = 'UTC') => new Intl.DateTimeFormat('en', { calendar: name, year: 'numeric', month: 'numeric', day: 'numeric', timeZone }).format(time);
log(day('islamic', 1728000000000), day('islamic-rgsa', 1728000000000), day('islamic-tbla', 1728000000000));
log(day('islamic', -627048000000), day('islamic', -627141600000, 'Etc/GMT-14'), day('islamic', -42521673600000));
const taken = (name) => { try { return Temporal.PlainDate.from('2024-10-04').withCalendar(name).toLocaleString('en-u-ca-islamic'); } catch (error) { return error.name; } };
log(taken('islamic-civil'), taken('islamic-tbla'), taken('persian'));
/* v8:
"islamic" "islamic"
"islamic-rgsa" "islamic-civil" "islamic-umalqura"
"islamic islamic-civil islamic-rgsa islamic-tbla islamic-umalqura"
"4/2/1446 AH" "4/2/1446 AH" "4/1/1446 AH"
"5/1/1369 AH" "4/30/1369 AH" "1/1/1 AH"
"4/2/1446 AH" "4/2/1446 AH" "RangeError"
spidermonkey, javascriptcore, test262:
"islamic-tbla" "islamic-tbla"
"gregory" "islamic-civil" "islamic-umalqura"
"islamic-civil islamic-tbla islamic-umalqura"
"4/1/1446 AH" "10/4/2024" "4/1/1446 AH"
"4/29/1369 AH" "4/29/1369 AH" "1/1/1 AH"
"RangeError" "4/1/1446 AH" "RangeError"
*/
