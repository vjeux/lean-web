// Which pattern ICU, and with it every engine, takes for fields that no pattern has together, and how wide hours are (DIFFERENCES.md): of two patterns with as many fields the one with the era, where UTS #35 has the one
// with the month or the day; no era beside a year whose own patterns in the data all have one; and hours of two digits where they are asked for, whatever the locale's pattern has.
const at = (locale, options) => new Intl.DateTimeFormat(locale, { timeZone: 'UTC', ...options }).format(1e12).replace(/[\u00A0\u202F]/g, '_');
for (const locale of ['en', 'de', 'es']) log(locale, at(locale, { era: 'short', month: 'short' }), at(locale, { era: 'short', day: 'numeric' }));
for (const month of ['numeric', 'short']) log('da', month, at('da-u-ca-buddhist', { year: 'numeric', month, day: 'numeric' }));
for (const hour of ['numeric', '2-digit']) log('en', hour, at('en', { hour }), at('am', { hour, hour12: false }));
/* all:
"en" "AD (month: Sep)" "AD (day: 9)"
"de" "n. Chr. (Monat: Sep)" "n. Chr. (Tag: 9)"
"es" "d. C. (mes: sept)" "d. C. (día: 9)"
"da" "numeric" "9.9.2544"
"da" "short" "9. sep. 2544 BE"
"en" "numeric" "1 AM" "1"
"en" "2-digit" "01 AM" "01"
*/
