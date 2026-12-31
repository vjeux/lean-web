// not yet: spidermonkey, javascriptcore
// The hours of a style in a calendar that is not the locale's own (ECMA-402 §11.1.2 takes the hour cycle that the locale prefers). Where a locale has a time of its own for the Gregorian calendar alone, its parent can have other hours.
const time = (locale, calendar, options) => {
  const format = new Intl.DateTimeFormat(locale, { calendar, timeZone: 'UTC', ...options });
  return format.resolvedOptions().hourCycle + ' ' + format.format(1767229261000).replace(/[\u200E\u200F]/g, '');
};
for (const locale of ['en-GB', 'es-MX', 'de']) for (const calendar of ['gregory', 'hebrew', 'japanese']) log(locale, calendar, time(locale, calendar, { timeStyle: 'short' }), time(locale, calendar, { hour: 'numeric', minute: 'numeric' }));
/* v8, test262:
"en-GB" "gregory" "h23 01:01" "h23 01:01"
"en-GB" "hebrew" "h23 01:01" "h23 01:01"
"en-GB" "japanese" "h23 01:01" "h23 01:01"
"es-MX" "gregory" "h12 1:01 a.m." "h12 1:01 a.m."
"es-MX" "hebrew" "h12 1:01 a.m." "h12 01:01 a.m."
"es-MX" "japanese" "h12 01:01 a.m." "h12 01:01 a.m."
"de" "gregory" "h23 01:01" "h23 01:01"
"de" "hebrew" "h23 01:01" "h23 01:01"
"de" "japanese" "h23 01:01" "h23 01:01"
spidermonkey, javascriptcore:
"en-GB" "gregory" "h23 01:01" "h23 01:01"
"en-GB" "hebrew" "h12 1:01 am" "h23 01:01"
"en-GB" "japanese" "h23 01:01" "h23 01:01"
"es-MX" "gregory" "h12 1:01 a.m." "h12 1:01 a.m."
"es-MX" "hebrew" "h12 1:01 a.m." "h12 01:01 a.m."
"es-MX" "japanese" "h23 1:01" "h12 01:01 a.m."
"de" "gregory" "h23 01:01" "h23 01:01"
"de" "hebrew" "h23 01:01" "h23 01:01"
"de" "japanese" "h23 01:01" "h23 01:01"
*/
