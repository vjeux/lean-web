// not yet: javascriptcore
// A length is added in two steps: its years and months lead to a day of the calendar, and its weeks and days are counted from there (sec-temporal-nonisodateadd of the proposal "Intl era and monthCode"). So a year in
// the middle that JavaScriptCore has otherwise (temporal-published-years) shows in what comes of it, though neither the first nor the last day is in one: 2018 here, with a month that begins a day earlier.
const from = Temporal.PlainDate.from("2016-11-03").withCalendar("chinese");
const day = (date) => `${date.withCalendar("iso8601")}, ${date.monthCode} ${date.day}`;
log(day(from), day(from.add({ years: 2 })), day(from.add({ years: 2, days: 400 })));
log(day(from.add({ years: 3 })), day(from.add({ years: 3, days: 400 })));
/* v8, spidermonkey, test262:
"2016-11-03, M10 4" "2018-11-11, M10 4" "2019-12-16, M11 21"
"2019-10-31, M10 4" "2020-12-04, M10 20"
javascriptcore:
"2016-11-03, M10 4" "2018-11-10, M10 4" "2019-12-15, M11 20"
"2019-10-31, M10 4" "2020-12-04, M10 20"
*/
