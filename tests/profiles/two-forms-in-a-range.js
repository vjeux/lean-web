// not yet: v8, spidermonkey, javascriptcore
// A range can have one field in two forms: `tammi–toukokuu`, a short month and a long one, and the month of Persian with a sign for the year behind it at its end alone. The record that ECMA-402 has for a range says one form for each field
// (§11.2.3, table 6), so both are the same here.
const range = (locale, options, first, last) => new Intl.DateTimeFormat(locale, { ...options, calendar: 'gregory', timeZone: 'UTC' }).formatRange(first, last).replace(/[\u2009\u00A0]/g, ' ');
const [january, may] = [Date.UTC(2019, 0, 9), Date.UTC(2019, 4, 9)];
for (const month of ['long', 'short']) log(range('fi', { month }, january, may), range('fi', { year: 'numeric', month }, january, may));
log(range('fa', { year: 'numeric', month: 'long', day: 'numeric' }, january, may), range('fa', { dateStyle: 'long' }, january, may));
/* v8, javascriptcore:
"tammikuu–toukokuu" "tammikuu 2019–toukokuu 2019"
"tammi–touko" "tammi 2019–touko 2019"
"۹ ژانویه تا ۹ مهٔ ۲۰۱۹" "۹ ژانویه تا ۹ مهٔ ۲۰۱۹"
spidermonkey:
"tammi–toukokuu" "tammi–toukokuu 2019"
"tammi–toukokuu" "tammi–toukokuu 2019"
"۹ ژانویه تا ۹ مهٔ ۲۰۱۹" "۹ ژانویه تا ۹ مهٔ ۲۰۱۹"
test262:
"tammikuu–toukokuu" "tammikuu 2019–toukokuu 2019"
"tammi–touko" "tammi 2019–touko 2019"
"۹ ژانویه تا ۹ مه ۲۰۱۹" "۹ ژانویه تا ۹ مه ۲۰۱۹"
*/
