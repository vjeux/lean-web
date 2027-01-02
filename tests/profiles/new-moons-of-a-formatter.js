// not yet: javascriptcore
// Months of the Chinese and the Korean calendar begin with the new moon, whose day depends on how exactly it is reckoned when it is near midnight (ECMA-402 §11.5.12 leaves that to the implementation). Intl.DateTimeFormat and Temporal have it from
// two libraries in V8. The profile `javascriptcore` has the days of its engine in a formatter, and not yet in Temporal.
const day = (calendar, time) => new Intl.DateTimeFormat('en', { calendar, year: 'numeric', month: 'numeric', day: 'numeric', timeZone: 'UTC' }).format(time);
const plain = (calendar, time) => { const date = Temporal.Instant.fromEpochMilliseconds(time).toZonedDateTimeISO('UTC').withCalendar(calendar); return `${date.month}/${date.day}/${date.year}`; };
for (const calendar of ['chinese', 'dangi']) for (const time of [-125000000000000, -5000000000000, 1767225600000]) log(calendar, time, day(calendar, time), plain(calendar, time));
/* v8:
"chinese" -125000000000000 "10/27/-1992" "10/26/-1992"
"chinese" -5000000000000 "6/4/1811" "7/3/1811"
"chinese" 1767225600000 "11/13/2025" "12/13/2025"
"dangi" -125000000000000 "10/27/-1992" "10/26/-1992"
"dangi" -5000000000000 "6/4/1811" "7/3/1811"
"dangi" 1767225600000 "11/13/2025" "12/13/2025"
spidermonkey, test262:
"chinese" -125000000000000 "10/26/-1992" "10/26/-1992"
"chinese" -5000000000000 "6/3/1811" "7/3/1811"
"chinese" 1767225600000 "11/13/2025" "12/13/2025"
"dangi" -125000000000000 "10/26/-1992" "10/26/-1992"
"dangi" -5000000000000 "6/3/1811" "7/3/1811"
"dangi" 1767225600000 "11/13/2025" "12/13/2025"
javascriptcore:
"chinese" -125000000000000 "10/27/-1992" "10/27/-1992"
"chinese" -5000000000000 "6/4/1811" "7/4/1811"
"chinese" 1767225600000 "11/13/2025" "12/13/2025"
"dangi" -125000000000000 "10/27/-1992" "10/27/-1992"
"dangi" -5000000000000 "6/4/1811" "7/4/1811"
"dangi" 1767225600000 "11/13/2025" "12/13/2025"
*/
