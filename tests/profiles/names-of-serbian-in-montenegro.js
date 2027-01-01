// The names of currencies, units and time zones in `sr-Cyrl-ME` (ECMA-402 §9.1 leaves the words of a locale to the implementation). The locale data have none there, and by UTS #35 Part 1, `#Parent_Locales` those of `sr-Cyrl` stand for them. All three engines have
// them in Latin letters, and everything else in Cyrillic ones.
const words = (locale) => [
  new Intl.DisplayNames(locale, { type: 'currency' }).of('USD'), new Intl.NumberFormat(locale, { style: 'unit', unit: 'meter', unitDisplay: 'long' }).format(2),
  new Intl.DurationFormat(locale, { style: 'long' }).format({ hours: 2 }), new Intl.DateTimeFormat(locale, { timeZone: 'Europe/Paris', timeZoneName: 'long' }).formatToParts(0).at(-1).value,
  new Intl.DisplayNames(locale, { type: 'region' }).of('FI'), new Intl.DateTimeFormat(locale, { month: 'long', timeZone: 'UTC' }).format(0), new Intl.RelativeTimeFormat(locale).format(3, 'month')].join(' | ');
for (const locale of ['sr-Cyrl-ME', 'sr-Cyrl', 'sr-Latn-ME']) log(locale, words(locale));
log(['sr-Cyrl-ME', 'sr-Cyrl'].map((locale) => new Intl.NumberFormat(locale, { style: 'currency', currency: 'EUR', currencyDisplay: 'name' }).format(5)).join(' | '));
/* all:
"sr-Cyrl-ME" "američki dolar | 2 metra | 2 sata | Srednjeevropsko standardno vreme | Финска | јануар | за 3 месеца"
"sr-Cyrl" "амерички долар | 2 метра | 2 сата | Средњеевропско стандардно време | Финска | јануар | за 3 месеца"
"sr-Latn-ME" "američki dolar | 2 metra | 2 sata | Srednjeevropsko standardno vreme | Finska | januar | za 3 meseca"
"5,00 evra | 5,00 евра"
*/
