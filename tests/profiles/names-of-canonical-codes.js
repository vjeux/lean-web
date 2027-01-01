// The code of a script or a calendar is looked for as it is given, in the letters of its form (ECMA-402 §12.5.1, steps 3 and 5): `Qaai` is an old code of `Zinh`, and `islamicc` one of `islamic-civil`. SpiderMonkey puts it into its canonical form, and has no name for
// `islamic-rgsa`.
const name = (type, code) => String(new Intl.DisplayNames('en', { type, fallback: 'none' }).of(code));
log(['Qaai', 'Zinh', 'Latn', 'qaai'].map((code) => name('script', code)).join(' | '));
log(['islamicc', 'islamic-civil', 'gregory', 'ethiopic-amete-alem', 'ethioaa', 'islamic-rgsa', 'islamic'].map((code) => name('calendar', code)).join(' | '));
log(new Intl.DisplayNames('en', { type: 'script' }).of('Qaai'), new Intl.DisplayNames('en', { type: 'calendar' }).of('islamicc'));
/* v8, javascriptcore, test262:
"undefined | Inherited | Latin | undefined"
"undefined | Hijri Calendar (tabular, civil epoch) | Gregorian Calendar | Ethiopic Amete Alem Calendar | Ethiopic Amete Alem Calendar | Hijri Calendar (Saudi Arabia, sighting) | Hijri Calendar"
"Qaai" "islamicc"
spidermonkey:
"Inherited | Inherited | Latin | Inherited"
"Hijri Calendar (tabular, civil epoch) | Hijri Calendar (tabular, civil epoch) | Gregorian Calendar | Ethiopic Amete Alem Calendar | Ethiopic Amete Alem Calendar | undefined | Hijri Calendar"
"Inherited" "Hijri Calendar (tabular, civil epoch)"
*/
