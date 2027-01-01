// not yet: javascriptcore
// In the format of a date, the day is "from 01 to 31" whatever the month (§21.4.1.32), so 30 February is the first of March. JavaScriptCore has no such date.
for (const text of ['2024-02-30T00:00Z', '2023-02-29', '2024-04-31', '2024-02-29']) log(text, Date.parse(text));
/* v8, spidermonkey, test262:
"2024-02-30T00:00Z" 1709251200000
"2023-02-29" 1677628800000
"2024-04-31" 1714521600000
"2024-02-29" 1709164800000
javascriptcore:
"2024-02-30T00:00Z" NaN
"2023-02-29" NaN
"2024-04-31" NaN
"2024-02-29" 1709164800000
*/
