// What ICU, and with it every engine, writes around numbers otherwise than UTS #35 (DIFFERENCES.md): a percentage and an amount in a compact form, which the locale data have no patterns for; a sign in front of an amount whose negative
// pattern has brackets; what both numbers of a range have, which is one thing for ICU, and the spaces beside its sign; and the percent sign behind what is no number.
const shown = (text) => text.replace(/\u00A0/g, '_');
const format = (locale, options) => new Intl.NumberFormat(locale, options);
const compact = { notation: 'compact' }, long = { notation: 'compact', compactDisplay: 'long' }, dollars = { style: 'currency', currency: 'USD' };
log(shown(format('en', { style: 'percent', ...compact }).format(12.34)), shown(format('en', { ...dollars, ...long }).format(123456)));
const books = { ...dollars, currencySign: 'accounting', signDisplay: 'always' };
log(shown(format('en', books).format(5)), shown(format('en', books).formatRange(5, 5)));
log(shown(format('en', long).formatRange(3e6, 5e6)), shown(format('de', { style: 'currency', currency: 'EUR', currencyDisplay: 'code', ...compact }).formatRange(2e6, 5e6)));
log(shown(format('en').formatRange(-5, 3)), shown(format('en').formatRange(-5, -3)), shown(format('en', dollars).formatRange(3, 5)), shown(format('en', { style: 'percent' }).formatRange(0.03, 0.05)));
log(shown(format('en', { style: 'percent' }).format(NaN)), shown(format('en', dollars).format(NaN)));
/* all:
"1.2K%" "$123K"
"+$5.00" "~+$5.00"
"3–5 million" "2–5_Mio._EUR"
"-5 – 3" "-5 – -3" "$3.00 – $5.00" "3% – 5%"
"NaN%" "$NaN"
*/
