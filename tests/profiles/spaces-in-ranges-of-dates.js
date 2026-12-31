// The data have a thin space, U+2009, on both sides of the sign in a range of dates. ECMA-402 leaves the patterns to the implementation (§11.2.3).
const spaces = (text) => text.replace(/[\u00A0\u2009\u202F]/g, (c) => '<' + c.codePointAt(0).toString(16).toUpperCase() + '>');
const range = (locale, options, to) => spaces(new Intl.DateTimeFormat(locale, { ...options, timeZone: 'UTC' }).formatRange(0, to));
for (const locale of ['en', 'de', 'fr', 'ja']) log(locale, range(locale, { timeStyle: 'short', hourCycle: 'h23' }, 46800000), range(locale, { dateStyle: 'medium' }, 1e10));
/* v8, test262:
"en" "00:00<2009>–<2009>13:00" "Jan 1<2009>–<2009>Apr 26, 1970"
"de" "00:00–13:00 Uhr" "01.01.<2009>–<2009>26.04.1970"
"fr" "00:00<2009>–<2009>13:00" "1 janv.<2009>–<2009>26 avr. 1970"
"ja" "0時00分～13時00分" "1970/01/01～1970/04/26"
spidermonkey, javascriptcore:
"en" "00:00 – 13:00" "Jan 1 – Apr 26, 1970"
"de" "00:00–13:00 Uhr" "01.01. – 26.04.1970"
"fr" "00:00 – 13:00" "1 janv. – 26 avr. 1970"
"ja" "0時00分～13時00分" "1970/01/01～1970/04/26"
*/
