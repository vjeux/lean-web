// The calendars that have the months of the Gregorian one, but other years, before it began on October 15, 1582 (ECMA-402 §11.5.12 leaves to the implementation how a calendar counts; "Intl era and monthCode" has them as the calendar of ISO 8601).
const day = (calendar, y, m, d) => new Intl.DateTimeFormat('en', { calendar, year: 'numeric', month: 'numeric', day: 'numeric', weekday: 'short', timeZone: 'UTC' }).format(new Date(0).setUTCFullYear(y, m - 1, d));
for (const calendar of ['buddhist', 'japanese', 'roc', 'gregory', 'coptic', 'chinese']) log(calendar, day(calendar, 1582, 10, 14), day(calendar, 1582, 10, 15), day(calendar, 1000, 2, 28));
// March 1 in the year -4 is a leap day before it in one of the two calendars.
log(day('buddhist', -4, 2, 27), day('buddhist', -4, 2, 28), day('buddhist', -4, 3, 1));
/* v8, javascriptcore:
"buddhist" "Thu, 10/4/2125 BE" "Fri, 10/15/2125 BE" "Fri, 2/23/1543 BE"
"japanese" "Thu, 10/4/10 Tenshō (1573–1592)" "Fri, 10/15/10 Tenshō (1573–1592)" "Fri, 2/23/2 Chōhō (999–1004)"
"roc" "Thu, 10/4/330 B.R.O.C." "Fri, 10/15/330 B.R.O.C." "Fri, 2/23/912 B.R.O.C."
"gregory" "Thu, 10/14/1582" "Fri, 10/15/1582" "Fri, 2/28/1000"
"coptic" "Thu, 2/7/1299 AM" "Fri, 2/8/1299 AM" "Fri, 6/28/716 AM"
"chinese" "Thu, 9/18/1582" "Fri, 9/19/1582" "Fri, 1/16/1000"
"Tue, 2/29/539 BE" "Wed, 3/1/539 BE" "Fri, 3/3/539 BE"
spidermonkey:
"buddhist" "Thu, 10/14/2125 BE" "Fri, 10/15/2125 BE" "Fri, 2/28/1543 BE"
"japanese" "Thu, 10/14/1582 A" "Fri, 10/15/1582 A" "Fri, 2/28/1000 A"
"roc" "Thu, 10/14/330 B.R.O.C." "Fri, 10/15/330 B.R.O.C." "Fri, 2/28/912 B.R.O.C."
"gregory" "Thu, 10/14/1582" "Fri, 10/15/1582" "Fri, 2/28/1000"
"coptic" "Thu, 2/7/1299 AM" "Fri, 2/8/1299 AM" "Fri, 6/28/716 AM"
"chinese" "Thu, 9/18/1582" "Fri, 9/19/1582" "Fri, 1/16/1000"
"Tue, 2/27/539 BE" "Wed, 2/28/539 BE" "Fri, 3/1/539 BE"
test262:
"buddhist" "Thu, 10/14/2125 BE" "Fri, 10/15/2125 BE" "Fri, 2/28/1543 BE"
"japanese" "Thu, 10/14/10 Tenshō (1573–1592)" "Fri, 10/15/10 Tenshō (1573–1592)" "Fri, 2/28/2 Chōhō (999–1004)"
"roc" "Thu, 10/14/330 B.R.O.C." "Fri, 10/15/330 B.R.O.C." "Fri, 2/28/912 B.R.O.C."
"gregory" "Thu, 10/14/1582" "Fri, 10/15/1582" "Fri, 2/28/1000"
"coptic" "Thu, 2/7/1299 AM" "Fri, 2/8/1299 AM" "Fri, 6/28/716 AM"
"chinese" "Thu, 9/18/1582" "Fri, 9/19/1582" "Fri, 1/16/1000"
"Tue, 2/27/539 BE" "Wed, 2/28/539 BE" "Fri, 3/1/539 BE"
*/
