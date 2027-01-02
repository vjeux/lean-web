// not yet: spidermonkey
// An hour up to 24 that is asked for as `numeric`, alone and beside the name of a time zone (ECMA-402 §11.2.3 leaves the patterns to the implementation). The locale data have a pattern with one digit for an hour with minutes, seconds and a zone in German, and one
// with two digits for an hour with minutes alone.
const hour = (locale, options) => new Intl.DateTimeFormat(locale, { hour: 'numeric', hour12: false, timeZone: 'Europe/Paris', ...options }).formatToParts(Date.UTC(2001, 8, 9, 3, 6, 4)).find(({ type }) => type === 'hour').value;
const [minute, second] = ['numeric', 'numeric'];
for (const locale of ['de', 'fr', 'fa', 'en']) {
  log(locale, hour(locale, {}), hour(locale, { minute }), hour(locale, { minute, second }), ...['short', 'long', 'shortOffset', 'longGeneric'].map((timeZoneName) => hour(locale, { minute, second, timeZoneName })), hour(locale, { minute, timeZoneName: 'short' }));
}
/* v8, javascriptcore, test262:
"de" "05" "05" "05" "5" "5" "05" "05" "05"
"fr" "05" "05" "05" "5" "5" "05" "05" "05"
"fa" "۵" "۵" "۵" "۵" "۵" "۵" "۵" "۵"
"en" "05" "05" "05" "05" "05" "05" "05" "05"
spidermonkey:
"de" "05" "05" "05" "05" "05" "05" "05" "05"
"fr" "05" "05" "05" "05" "05" "05" "05" "05"
"fa" "۵" "۵" "۵" "۵" "۵" "۵" "۵" "۰۵"
"en" "05" "05" "05" "05" "05" "05" "05" "05"
*/
