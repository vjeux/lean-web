// not yet: v8, spidermonkey
// How wide minutes and seconds are (ECMA-402 §11.2.3 leaves the patterns to the implementation): as the pattern of the locale has them, or as a program asks for them. With `h24` V8 has a pattern of its own for hours and minutes.
const time = (locale, options) => new Intl.DateTimeFormat(locale, { ...options, timeZone: 'UTC' }).format(3661000);
for (const locale of ['en', 'bg', 'fi', 'fa', 'de']) {
  log(locale, time(locale, { minute: '2-digit', second: '2-digit' }), time(locale, { minute: '2-digit' }), time(locale, { second: '2-digit' }), time(locale, { hour: 'numeric', minute: '2-digit', hourCycle: 'h23' }), time(locale, { minute: '2-digit', second: '2-digit', fractionalSecondDigits: 2 }));
}
log(...['af', 'az', 'de', 'en'].map((locale) => time(locale, { hour: 'numeric', minute: 'numeric', hourCycle: 'h24' })));
/* v8:
"en" "01:01" "1" "1" "01:01" "01:01.00"
"bg" "1:01" "1" "1" "1:01" "1:01,00"
"fi" "1.01" "1" "1" "1.01" "1.01,00"
"fa" "۱:۰۱" "۱" "۱" "۱:۰۱" "۱:۰۱٫۰۰"
"de" "01:01" "1" "1" "1:01" "01:01,00"
"1:01" "1:01" "1:01" "01:01"
spidermonkey:
"en" "01:01" "01" "01" "01:01" "01:01.00"
"bg" "01:01" "01" "01" "1:01" "01:01,00"
"fi" "01.01" "01" "01" "1.01" "01.01,00"
"fa" "۰۱:۰۱" "۰۱" "۰۱" "۱:۰۱" "۰۱:۰۱٫۰۰"
"de" "01:01" "01" "01" "01:01" "01:01,00"
"01:01" "01:01" "01:01" "01:01"
javascriptcore, test262:
"en" "01:01" "1" "1" "01:01" "01:01.00"
"bg" "1:01" "1" "1" "1:01" "1:01,00"
"fi" "1.01" "1" "1" "1.01" "1.01,00"
"fa" "۱:۰۱" "۱" "۱" "۱:۰۱" "۱:۰۱٫۰۰"
"de" "01:01" "1" "1" "1:01" "01:01,00"
"01:01" "01:01" "01:01" "01:01"
*/
