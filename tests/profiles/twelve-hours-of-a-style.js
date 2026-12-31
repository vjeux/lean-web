// A format has one width for its hour (ECMA-402 §11.2.3.1), so a time style that has two digits for twenty-four hours has them for twelve, too, unless the data of the locale have another width there, as in English.
const hour = (locale, options) => new Intl.DateTimeFormat(locale, { ...options, timeZone: 'UTC' }).formatToParts(3600000).find((part) => part.type === 'hour').value;
for (const locale of ['en', 'ja', 'fr', 'de']) log(locale, ...['h12', 'h23'].map((hourCycle) => hour(locale, { timeStyle: 'short', hourCycle }) + ' ' + hour(locale, { dateStyle: 'short', timeStyle: 'short', hourCycle })));
/* v8, javascriptcore, test262:
"en" "1 1" "01 01"
"ja" "1 1" "1 1"
"fr" "01 01" "01 01"
"de" "01 01" "01 01"
spidermonkey:
"en" "1 1" "01 01"
"ja" "1 1" "1 1"
"fr" "1 1" "01 01"
"de" "1 1" "01 01"
*/
